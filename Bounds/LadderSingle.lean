import Bounds.LadderSingleInduct

/-!
# A square-root saving with one exception

All expectations here are finite averages on binary residues.
The policy bound implies a lower bound for the distance between
the weighted up rate and one half, valid uniformly in the price.
-/

noncomputable section
namespace Bounds.Single
open Density Price Finset

variable {m n : ℕ} {t : ℝ}

/-- Summing the linear bound on successive differences gives
a smaller sufficient horizon as m grows. -/
theorem V_sum (m : ℕ) : V m 0 ≤ 160*m+5*m^2 := by
  suffices prefixCost m ≤ 160*m+5*m^2 from (Nat.sub_le ..).trans this
  induction m with
  | zero => simp [prefixCost]
  | succ m ih =>
    have h : weight m ≤ 160+10*m := by
      unfold weight
      have := ν_sum m
      omega
    rw [prefixCost,sum_range_succ]
    unfold prefixCost at ih
    nlinarith

theorem saving (hm : 0 < m) (hn : 2*V m 0 ≤ n) :
    base n ≤ n/2-(m:ℝ)/2 := by
  have hp : 0 < n := by rw [V_start hm] at hn; omega
  have hp' : 0 < (n:ℝ) := by exact_mod_cast hp
  let q := (m:ℝ)/n
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q*n = m := div_mul_cancel₀ _ hp'.ne'
  have h₀ := (comparison hm hq hq'.le).base
  have h₁ : 2*(V m 0:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [h₀,hq',mul_le_mul_of_nonneg_left h₁ hq]

theorem finite (hm : 0 < m) (hn : 320*m+10*m^2 ≤ n) :
    ∃ P : Budget.Policy n, (∀ x, P.e x ≤ 1) ∧ P.ups ≤ n/2-(m:ℝ)/2 := by
  obtain ⟨P,hP,he⟩ := best_policy n
  refine ⟨P,he,?_⟩
  simp only [Budget.Policy.ups,hP]
  exact saving hm (by have := V_sum m; omega)

theorem single (m : ℕ) (hm : 0 < m) :
    ∃ P : Budget.Policy (340*m^2), (∀ x, P.e x ≤ 1) ∧
      P.ups ≤ ((340*m^2:ℕ):ℝ)/2-(m:ℝ)/2 :=
  finite hm (by nlinarith)

theorem weighted (hm : 0 < m) (hn : 320*m+10*m^2 ≤ n)
    (ht : 0 ≤ t) : Price.mean t n ≤ n/2-(m:ℝ)/2+t := by
  obtain ⟨P,hP,h⟩ := finite hm hn
  have ha (x : ℕ) : A t n x ≤ (P.a x:ℝ)+t := by
    apply (A_le t ht (P.path x)).trans
    gcongr
    exact mul_le_of_le_one_right ht (by exact_mod_cast hP x)
  unfold Price.mean
  apply (avg_mono n ha).trans
  simp_rw [add_comm (↑(P.a _):ℝ) t]
  rw [avg_add,add_comm t]
  exact add_le_add_left h t

theorem single_mean (m : ℕ) (hm : 0 < m) (t : ℝ) (ht : 0 ≤ t) :
    Price.mean t (340*m^2) ≤ ((340*m^2:ℕ):ℝ)/2 - (m:ℝ)/2 + t :=
  weighted hm (by nlinarith) ht

theorem gap_rate (t : ℝ) (ht : 0 ≤ t) :
    1/(1360+160*t) ≤ 1/2 - Price.μ t := by
  let m := ⌈1+4*t⌉₊
  let n := 320*m+10*m^2
  have h₀ : 1+4*t ≤ (m:ℝ) := Nat.le_ceil _
  have h₁ : (m:ℝ) < 1+4*t+1 := Nat.ceil_lt_add_one (by positivity)
  have hm : 0 < m := by exact_mod_cast (by linarith : 0 < (m:ℝ))
  have hn : 0 < (n:ℝ) := by unfold n; positivity
  have h₂ : (m:ℝ)/4 ≤ (1/2-Price.μ t)*n := by
    have hw := weighted hm (show 320*m+10*m^2 ≤ n by exact le_rfl) ht
    linarith only [hw,μ_mean _ ht n,h₀]
  have h₃ : 4*(n:ℝ) ≤ (1360+160*t)*m := by
    unfold n
    push_cast
    linarith only [mul_le_mul_of_nonneg_left h₁.le (Nat.cast_nonneg m)]
  apply le_of_mul_le_mul_right _ hn
  rw [one_div,← div_eq_inv_mul]
  exact ((div_le_iff₀ (by positivity : 0 < 1360+160*t)).mpr
    (by linarith only [h₃] : (n:ℝ) ≤ m/4*(1360+160*t))).trans h₂

#print axioms single
#print axioms single_mean
#print axioms gap_rate

end Bounds.Single
