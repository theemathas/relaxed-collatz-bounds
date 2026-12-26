import Bounds.VariableCount

/-! Exponential natural-density lower tails for physical path length
under a variable exception budget, including simultaneous estimates. -/

noncomputable section
namespace Bounds.Variable
open Density Real Finset
open scoped Classical

variable {A Q E L P K : ℝ} {x N : ℕ}

theorem Fast.bulk (hQ : 1 ≤ Q) (hA : 1000000*Q ≤ A) (hE : 1 ≤ E) (hx : x < N)
    (h : Fast (10000*A) E x) : 0 < x ∧ E < log x ∧ log x ≤ log N := by
  have h₁ := h.limit (by linarith only [hQ,hA])
  have h₂ : 0 < x := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,log_zero] at h₁
    linarith only [hE,h₁]
  exact ⟨h₂,h₁,log_le_log (Nat.cast_pos.mpr h₂) (Nat.cast_le.mpr hx.le)⟩

theorem Fast.decompose (hQ : 1 ≤ Q) (hA : 1000000*Q ≤ A) (hE : 1 ≤ E) (hx : x < N)
    (h : Fast (10000*A) E x) :
    Small E (log N) x ∨ Test A Q E (log N) 0 x ∨ 1/400 ≤ credit A Q E (log N) x := by
  obtain ⟨hx',h₁,h₂⟩ := h.bulk hQ hA hE hx
  by_cases h₃ : log N ≤ 2*log x
  · obtain ⟨a,b,y,e,p⟩ := h.first (by linarith only [hQ,hA]) hE hx' h₂ h₃
    have hL := hE.trans (h₁.le.trans h₂)
    right
    rcases le_or_gt (b:ℝ) (log N/4) with hb|hb
    · exact .inl (p.early hQ hA hE hL hx' hb)
    exact .inr (p.credit hQ hA hE hL hx' hb)
  exact .inl ⟨hx',by linarith only [h₁,h₃]⟩

theorem tail (p : Law P K) (hA : 1000000*coeff P K ≤ A)
    (N : ℕ) (hE : 1 ≤ E) :
    mass N (Fast (10000*A) E) ≤ 50000*N*exp (-E) := by
  have hQ := coeff_pos p
  by_cases h : ∃ x < N, Fast (10000*A) E x
  · obtain ⟨x,hx,h⟩ := h
    obtain ⟨_,h₁,h₂⟩ := h.bulk hQ hA hE hx
    have hN : 0 < N := by omega
    have hA' : 0 ≤ A := by linarith only [hQ,hA]
    have hL := hE.trans (h₁.le.trans h₂)
    apply le_trans (mass_mono le_rfl (fun _ hy q => q.decompose hQ hA hE hy))
    apply le_trans (mass_or ..)
    refine le_trans (add_le_add (mass_small_log hN E) ((mass_or ..).trans
      (add_le_add (mass_first p hN rfl hA' hE) (mass_credit p hN rfl hA' hE hL)))) ?_
    linarith only [show 0 ≤ N*exp (-E) by positivity]
  rw [mass_zero (fun _ hx q => h ⟨_,hx,q⟩)]
  positivity

theorem lower : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (E : ℝ), 1 ≤ E →
    mass N (fun x => ∃ a b e, Trace x a b 1 e ∧ (e:ℝ) ≤ E ∧
      (a:ℝ)+b+C*√(E*log x) < 3/log (4/3)*log x) ≤ 50000*N*exp (-E) := by
  obtain ⟨P,K,p⟩ := law
  let A := 1000000*coeff P K
  have ha : 0 < A := by
    unfold A
    linarith only [coeff_pos p]
  exact ⟨10000*A,by positivity,fun N _ hE => tail p le_rfl N hE⟩

theorem geometric (n : ℕ) : ∑ e ∈ range n, exp (-(e:ℝ)) ≤ 2 := by
  suffices ∑ e ∈ range n, exp (-(e:ℝ)) ≤ 2-2*exp (-(n:ℝ)) by
    linarith only [this,exp_pos (-(n:ℝ))]
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos (-((n:ℝ)+1))).le
    rw [←exp_add,show 1+-((n:ℝ)+1) = -(n:ℝ) by ring] at h
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [h,ih]

theorem simultaneous : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (u : ℝ), 1 ≤ u →
    mass N (fun x => ∃ a b e, Trace x a b 1 e ∧
      (a:ℝ)+b+C*√((u+e)*log x) < 3/log (4/3)*log x) ≤ 100000*N*exp (-u) := by
  obtain ⟨P,K,p⟩ := law
  let A := 1000000*coeff P K
  have ha : 0 < A := by
    unfold A
    linarith only [coeff_pos p]
  refine ⟨10000*A,by positivity,?_⟩
  intro N u hu
  let m := ⌈log (N:ℝ)⌉₊
  apply le_trans (mass_union (H:=m) (fun e => Fast (10000*A) (u+e)) _)
  · calc
      _ ≤ ∑ e ∈ range m, 50000*N*exp (-(u+e:ℝ)) := by
        exact sum_le_sum (fun e _ => tail p le_rfl N
          (hu.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))))
      _ = (50000*N*exp (-u))*∑ e ∈ range m, exp (-(e:ℝ)) := by
        rw [mul_sum]
        simp_rw [neg_add,exp_add,mul_assoc]
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left (geometric m)
          (show 0 ≤ 50000*N*exp (-u) by positivity)]
  intro x hx h
  obtain ⟨a,b,e,q,h⟩ := h
  have h' : Fast (10000*A) (u+e) x :=
    ⟨a,b,e,q,le_add_of_nonneg_left (zero_le_one.trans hu),h⟩
  have hE : 1 ≤ u+e := hu.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  obtain ⟨_,h₁,h₂⟩ := h'.bulk (coeff_pos p) le_rfl hE hx
  exact ⟨e,Nat.lt_ceil.mpr (by linarith only [h₁,h₂,hu]),h'⟩

end Bounds.Variable
