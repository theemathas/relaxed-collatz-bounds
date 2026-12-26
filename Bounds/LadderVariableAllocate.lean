import Bounds.LadderVariablePath

/-! Allocate a fixed small fraction of the budget to the first stage.
The constants leave room for an arbitrary quadratic terminal bound. -/

noncomputable section
namespace Bounds.Variable
open Real Density Finset

variable {E L A M d : ℝ}

theorem choose_front (he : 100000 ≤ E) (hl : E ≤ L) :
    ∃ m u : ℕ, 0 < m ∧ E ≤ 100000*u ∧ 50000*(u:ℝ) ≤ E ∧
      200 ≤ ((340*m^2*u:ℕ):ℝ) ∧ 4*((340*m^2*u:ℕ):ℝ) ≤ L ∧
      √(E*L) ≤ 200000*((m:ℝ)*u) := by
  have hp : 0 < E := by linarith
  let u := ⌈E/100000⌉₊
  let m := ⌊√(L/E)⌋₊
  have hu : E ≤ 100000*u := by
    linarith only [show E/100000 ≤ (u:ℝ) from Nat.le_ceil _]
  have hu' : 50000*(u:ℝ) ≤ E := by
    have h : (u:ℝ) < E/100000+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have h₁ : 1 ≤ √(L/E) := Real.one_le_sqrt.mpr ((one_le_div hp).mpr hl)
  have hm : 0 < m := Nat.floor_pos.mpr h₁
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm₁ : (m:ℝ) ≤ √(L/E) := Nat.floor_le (by positivity)
  have hm₂ : √(L/E) ≤ 2*(m:ℝ) := by
    linarith only [hm',show √(L/E) < (m:ℝ)+1 from Nat.lt_floor_add_one _]
  refine ⟨m,u,hm,hu,hu',?_,?_,?_⟩
  · have h : 1 ≤ u := by
      exact_mod_cast (show (1:ℝ) ≤ u by linarith only [hu,he])
    exact_mod_cast (show 200 ≤ 340*m^2*u by
      exact le_trans (by decide : 200 ≤ 340*1^2*1) (by gcongr; omega))
  · have hh : (m:ℝ)^2 * E ≤ L := by
      apply (le_div_iff₀ hp).mp
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hm₁ 2).trans_eq
        (sq_sqrt (div_nonneg (hp.le.trans hl) hp.le))
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hu' (sq_nonneg (m:ℝ)),hh,
      mul_nonneg (sq_nonneg (m:ℝ)) (Nat.cast_nonneg u)]
  calc
    √(E*L) = √(L/E)*E := by
      rw [sqrt_div (hp.le.trans hl),sqrt_mul hp.le,mul_comm (√E)]
      have he' : 0 < √E := sqrt_pos.mpr hp
      field_simp
      rw [sq_sqrt hp.le]
    _ ≤ 2*(m:ℝ)*(100000*u) := mul_le_mul hm₂ hu hp.le (by positivity)
    _ = _ := by ring

theorem afford (he : 1 ≤ E) (hl : E ≤ L) (ha : 1 ≤ A) (hm : 1 ≤ M)
    (hm' : 10^30*A*M ≤ √E) :
    100000 ≤ E ∧ A*M^2 ≤ E/100000000 ∧
    30+100000*√(M*L) + A*M^2+√(E*L)/100000000 ≤ √(E*L)/1600000 := by
  have hh : 0 ≤ E := zero_le_one.trans he
  have hq := hh.trans hl
  have h₁ : 10^30*M ≤ √E := by
    linarith only [hm',mul_le_mul_of_nonneg_right ha (zero_le_one.trans hm)]
  have h₂ : 10^30 ≤ √E := by linarith only [hm,h₁]
  have h₃ : √E ≤ E := by
    nlinarith only [sq_sqrt hh,mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr he)
      (sqrt_nonneg E)]
  have h₄ : A*M^2 ≤ E/100000000 := by
    linarith only [mul_le_mul_of_nonneg_right hm' (zero_le_one.trans hm),
      mul_le_mul_of_nonneg_right (show M ≤ √E by linarith only [h₁,hm]) (sqrt_nonneg E),
      sq_sqrt hh,hh]
  have h₅ : E ≤ √(E*L) := Real.le_sqrt_of_sq_le (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hl hh)
  have h₆ : √(M*L) ≤ √(E*L)/10^15 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    rw [div_pow,sq_sqrt (mul_nonneg hh hq)]
    linarith only [mul_le_mul_of_nonneg_right (h₁.trans h₃) hq]
  exact ⟨by linarith only [h₂,h₃],h₄,by linarith only [h₂,h₃,h₄,h₅,h₆]⟩

end Bounds.Variable
