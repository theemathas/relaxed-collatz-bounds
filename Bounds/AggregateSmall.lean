import Bounds.AggregateStep

/-! Small moment scale. Charge L√b per exception so both child prices
drop by a fixed amount after multiplication by l, as long as l√b ≥ 1.
For smaller l the same bound with a harmless additive loss follows by
comparing to l = 1/√b. -/

noncomputable section
namespace Bounds.Aggregate
open Density Real Finset

variable {b j : ℕ} {C B L t l : ℝ}

theorem coarse (ht : 0 ≤ t) (hl : 0 < l) (b : ℕ) :
    Estimate b t l ((b:ℝ)+l^2*b) := by
  intro w hw _
  rw [←avg_const b (exp _)]
  apply avg_mono
  intro x
  rw [payoff,exp_le_exp]
  linarith only [mul_nonneg hl.le (cost_nonneg ht hw x b),
    mul_nonneg (sq_nonneg (l-1)) (Nat.cast_nonneg (α:=ℝ) b),
    mul_nonneg hl.le (Nat.cast_nonneg b)]

theorem tiny (ht : 0 ≤ t) (hl : 0 < l) (hB : 1000 ≤ B) (hb : b < 1000) :
    Estimate b t l (B*(1+l^2*b)) := by
  apply (coarse ht hl b).weaken ht hl.le le_rfl
  have hb' : (b:ℝ)<1000 := by exact_mod_cast hb
  linarith only [hb',hB,mul_nonneg (show 0 ≤ B-1 by linarith)
    (show 0 ≤ l^2*b by positivity)]

theorem sqrt_gap (hj : j ∈ middle b) :
    199 * √(b:ℝ) ≥ 200 * √(j:ℝ) := by
  have hi := mid_iff.mp hj
  have hj' : 100*(j:ℝ) ≤ 99*b := by exact_mod_cast (show 100*j ≤ 99*b by omega)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  linarith only [hj',Nat.cast_nonneg (α:=ℝ) b]

theorem scaled_gap (hj : j ∈ middle b) (hl : 0 < l)
    (hL : 400*exp (10*B) ≤ L) (hs : 1 ≤ l*√(b:ℝ)) :
    2*exp (10*B) ≤ l*(L*√(b:ℝ)-L*√(j:ℝ)) := by
  have hL' : 0 < L := lt_of_lt_of_le (by positivity) hL
  linarith only [hL,mul_le_mul_of_nonneg_left hs hL'.le,
    mul_le_mul_of_nonneg_left (sqrt_gap hj) (mul_pos hl hL').le]

theorem lower_l {l' : ℝ} (h : Estimate b t l' (B*2))
    (hB : 1 ≤ B) (hl : 0 < l) (hl' : l ≤ l') :
    Estimate b t l (B*(3+l^2*b)) := by
  intro w hw hw'
  have h₁ : avg b (payoff t l w b) ≤ avg b (fun x => 1+payoff t l' w b x) := by
    apply avg_mono
    intro x
    by_cases hx : 0 ≤ (b:ℝ)/2-cost t w x b
    · exact le_add_of_nonneg_of_le zero_le_one (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hl' hx))
    exact (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hl.le (le_of_not_ge hx))).trans
      (le_add_of_nonneg_right (payoff_pos ..).le)
  rw [plus,avg_const] at h₁
  have h₂ : 1 ≤ exp (B*2) := one_le_exp_iff.mpr (by linarith)
  have h₃ := mul_le_mul_of_nonneg_right (add_one_le_exp B) (exp_pos (B*2)).le
  rw [←exp_add] at h₃
  have h₄ : B+B*2 ≤ B*(3+l^2*b) := by
    linarith only [mul_nonneg (show 0 ≤ B by linarith) (show 0 ≤ l^2*b by positivity)]
  linarith only [h₁,h₂,h₃,h w hw hw',exp_le_exp.mpr h₄,
    mul_le_mul_of_nonneg_right hB (exp_pos (B*2)).le]

theorem for_all_l (hb : 0 < b) (hB : 1 ≤ B) (ht : 0 ≤ t)
    (h : ∀ l : ℝ, 0 < l → 1 ≤ l*√(b:ℝ) → Estimate b t l (B*(1+l^2*b)))
    (hl : 0 < l) : Estimate b t l (B*(3+l^2*b)) := by
  by_cases hs : 1 ≤ l*√(b:ℝ)
  · exact (h l hl hs).weaken ht hl.le le_rfl (by linarith only [hB])
  have hp : 0 < √(b:ℝ) := by positivity
  have he : (1/√(b:ℝ))*√(b:ℝ) = 1 := div_mul_cancel₀ _ hp.ne'
  have h' := h _ (by positivity : 0 < 1/√(b:ℝ)) he.ge
  have hh : (1/√(b:ℝ))^2*b = 1 := by
    rw [div_pow,one_pow,sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  rw [hh,one_add_one_eq_two] at h'
  exact lower_l h' hB hl ((le_div_iff₀ hp).mpr (le_of_not_ge hs))

theorem small (hF : Family C) (hC : 1 ≤ C) (hB : C+1000 ≤ B)
    (hL : 400*exp (10*B) ≤ L) (hb : 0 < b) (hl : 0 < l) :
    Estimate b (L*√(b:ℝ)) l (B*(3+l^2*b)) := by
  have hB' : 1000 ≤ B := by linarith only [hC,hB]
  have hL' : 0 < L := lt_of_lt_of_le (by positivity) hL
  induction b using Nat.strong_induction_on generalizing l with
  | h b ih =>
    have ht : 0 ≤ L*√(b:ℝ) := by positivity
    apply for_all_l hb (by linarith only [hB']) ht _ hl
    intro l hl hs
    by_cases h : b < 1000
    · exact tiny ht hl hB' h
    apply step (T:=fun j => L*√(j:ℝ)) (U:=fun j => B*(3+l^2*j))
      hF hC (le_of_not_gt h) ht hl (exp_pos (10*B))
    · linarith only [hB,mul_nonneg (show 0 ≤ B-C by linarith) (show 0 ≤ l^2*b by positivity)]
    · intro j hj
      have hj' := mid_iff.mp hj
      exact ⟨by positivity,scaled_gap hj hl hL hs,ih j hj'.1 (by omega) hl⟩
    intro j hj
    rw [←exp_add,exp_le_exp,Nat.cast_sub (mid_iff.mp hj).1.le]
    linarith only [hB']

end Bounds.Aggregate
