import Bounds.CouplingBranch

/-! A common prefix of length ≤ 3 at a tie. The displacement and the
counts stay uniformly bounded on every continuation. -/
noncomputable section
namespace Bounds.Coupling
open Real Density

theorem normalized (j x : ℕ) :
    (x:ℝ)/2^j ≤ (after j x:ℝ)/3^(ups j x) ∧
      (after j x:ℝ)/3^(ups j x) ≤ (x:ℝ)/2^j+1 := by
  induction j generalizing x with
  | zero => simp [ups,after]
  | succ j ih =>
    have h (x : ℕ) : (move x:ℝ) = (3^(x%2)*(x:ℝ)+((x%2:ℕ):ℝ))/2 := by
      rw [eq_div_iff (by norm_num),mul_comm]
      exact_mod_cast move_eq x
    obtain ⟨hl,hu⟩ := ih (move x)
    rw [after,ups_next,pow_add (3:ℝ),pow_succ (2:ℝ) j,mul_comm ((3:ℝ)^(x%2))]
    rw [h] at hl hu
    have hz : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    rcases show x%2=0 ∨ x%2=1 by omega with hx|hx
    · rw [hx] at hl hu ⊢
      push_cast at *
      norm_num only [pow_zero,one_mul,add_zero,div_one,mul_one] at *
      rw [div_div,mul_comm (2:ℝ)] at hl hu
      exact ⟨hl,hu⟩
    · rw [hx] at hl hu ⊢
      push_cast at *
      norm_num only [pow_one] at *
      field_simp at hl hu ⊢
      have hp : 0 ≤ (3:ℝ)^ups j (move x) := by positivity
      constructor <;> linarith [mul_le_mul_of_nonneg_right hz hp]

theorem small_gap {j D x y : ℕ} (hj : j ≤ 3) (h : |(x:ℝ) - y| ≤ D)
    (he : ups j y ≤ ups j x) :
    amp (ups j x - ups j y) (after j x) (after j y) ≤ 27*((D:ℝ)+2) := by
  have h₀ : (3:ℝ)^ups j y ≤ 27 := by
    simpa [show (3:ℝ)^3=27 by norm_num] using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) ((ups_le j y).trans hj))
  have hg : gap (ups j x-ups j y) (after j x) (after j y) =
      3^ups j y*((after j x:ℝ)/3^ups j x-(after j y:ℝ)/3^ups j y) := by
    rw [gap,pow_sub₀ _ (by norm_num) he]
    field_simp
  obtain ⟨hl,hu⟩ := normalized j x
  obtain ⟨hl',hu'⟩ := normalized j y
  have h₁ : |(x:ℝ)/2^j-y/2^j| ≤ D := by
    rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^j)]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans h
  have h₂ : |(after j x:ℝ)/3^ups j x-(after j y:ℝ)/3^ups j y| ≤ (D:ℝ)+1 := by
    rw [abs_le] at h₁ ⊢
    constructor <;> linarith
  rw [amp,hg,abs_mul,abs_of_pos (by positivity : (0:ℝ)<3^ups j y),sqrt_le_iff]
  refine ⟨by positivity,(mul_le_mul h₀ h₂ (abs_nonneg _) (by norm_num)).trans ?_⟩
  nlinarith [Nat.cast_nonneg (α:=ℝ) D]

end Bounds.Coupling
