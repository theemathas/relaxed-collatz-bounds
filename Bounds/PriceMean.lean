import Bounds.PriceMeanCost

/-! The variational price function, normalized per halving. -/

noncomputable section
namespace Bounds.Price
open Density Real Finset

variable {p : ℝ}

theorem mean_nonneg (t : ℝ) (ht : 0 ≤ t) (b : ℕ) : 0 ≤ mean t b := by
  simpa only [avg_const] using (avg_mono b (A_nonneg t ht b))

theorem μ_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ μ t :=
  iInf_nonneg (fun n => div_nonneg (mean_nonneg t ht _) (by positivity))

theorem mean_bdd (t : ℝ) (ht : 0 ≤ t) :
    BddBelow (Set.range (fun n : ℕ => mean t (n+1)/(n+1:ℝ))) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (mean_nonneg t ht _) (by positivity)

theorem μ_mean (t : ℝ) (ht : 0 ≤ t) (b : ℕ) : μ t*b ≤ mean t b := by
  cases b with
  | zero => simpa using mean_nonneg t ht 0
  | succ b =>
    rw [Nat.cast_add,Nat.cast_one]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < b+1)).mp (ciInf_le (mean_bdd t ht) b)

theorem μ_test (t : ℝ) (ht : 0 ≤ t) (h : μ t < p) :
    ∃ b : ℕ, 0 < b ∧ mean t b < p*b := by
  obtain ⟨n,hn⟩ := (ciInf_lt_iff (mean_bdd t ht)).mp h
  refine ⟨n+1,by omega,?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  exact (div_lt_iff₀ (by positivity)).mp hn

theorem le_μ (t : ℝ) (ht : 0 ≤ t) (h : ∀ b : ℕ, 0 < b → p*b ≤ mean t b) :
    p ≤ μ t := by
  by_contra! hz
  obtain ⟨b,hb,h'⟩ := μ_test t ht hz
  exact not_lt_of_ge (h b hb) h'

theorem μ_half (t : ℝ) (ht : 0 ≤ t) : μ t ≤ 1/2 := by
  have h := μ_mean t ht 1
  have h0 : A t 1 0 ≤ 0 := by simpa using A_le t ht (Trace.down (.nil 0))
  have h1 := A_bound t ht 1 1
  norm_num [mean,avg,sum_range_succ] at h
  rw [Nat.cast_one] at h1
  linarith

theorem μ_free : μ 0 = Density.μ := by
  have h : ∀ b, A 0 b = fun x => (best b x : ℝ) := fun b => funext (A_free b)
  simp only [μ,Density.μ,mean,Density.mean,h]

theorem A_increasing (t : ℝ) (ht : 0 ≤ t) (u : ℝ) (h : t ≤ u) (b x : ℕ) :
    A t b x ≤ A u b x := by
  obtain ⟨a,y,e,p,he⟩ := A_run u (ht.trans h) b x
  rw [he]
  exact (A_le t ht p).trans (by gcongr)

theorem μ_mono (t : ℝ) (ht : 0 ≤ t) (u : ℝ) (h : t ≤ u) : μ t ≤ μ u := by
  apply le_μ u (ht.trans h)
  exact fun b _ => (μ_mean t ht b).trans (avg_mono b (A_increasing t ht u h b))

theorem A_price (t : ℝ) (ht : 0 ≤ t) (u : ℝ) (hu : 0 ≤ u) (b x : ℕ) :
    A t b x ≤ A u b x + |t-u| *b := by
  obtain ⟨a,y,e,p,he⟩ := A_run u hu b x
  have h₁ : (e:ℝ) ≤ b := by
    linarith only [A_bound u hu b x,he,show 0 ≤ u*e by positivity,
      Nat.cast_le (α:=ℝ) |>.mpr p.exceptions]
  linarith only [he,A_le t ht p,mul_le_mul_of_nonneg_right (le_abs_self (t-u))
    (Nat.cast_nonneg e),mul_le_mul_of_nonneg_left h₁ (abs_nonneg (t-u))]

theorem mean_price (t : ℝ) (ht : 0 ≤ t) (u : ℝ) (hu : 0 ≤ u) (b : ℕ) :
    mean t b ≤ mean u b + |t-u| *b := by
  apply le_trans (avg_mono b (A_price t ht u hu b))
  change _ ≤ avg b (A u b) + _
  nth_rw 2 [←avg_const b (|t-u| *b)]
  simp only [avg,sum_add_distrib,add_div]
  exact le_rfl

theorem μ_price (t : ℝ) (ht : 0 ≤ t) (u : ℝ) (hu : 0 ≤ u) :
    μ t - |t-u| ≤ μ u := by
  apply le_μ u hu
  intro b _
  linarith only [μ_mean t ht b,mean_price t ht u hu b]

theorem μ_lip (t : ℝ) (ht : 0 ≤ t) (u : ℝ) (hu : 0 ≤ u) :
    |μ t - μ u| ≤ |t-u| := by
  have h₁ := μ_price t ht u hu
  have h₂ := μ_price u hu t ht
  rw [abs_sub_comm u] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Bounds.Price
