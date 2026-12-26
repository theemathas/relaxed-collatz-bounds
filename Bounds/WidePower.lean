import Bounds.WideMinor
import Bounds.WideMajor

/-! Power tails for the ordinary minimum on every small ternary
progression, through any fixed deadline coefficient above the
benchmark. The threshold has no lower growth requirement. -/
noncomputable section
namespace Bounds.Wide
open Real Filter Density

variable {C : ℝ}

theorem power (hc : benchmark < C) :
    ∃ β c H : ℝ, 0<β ∧ 0<c ∧ 0<H ∧
    ∀ᶠ M : ℕ in atTop, ∀ A d z : ℕ, (A:ℝ) ≤ β*M → d ≤ 3^A →
      mass (2^M) (fun x => miss C z (3^A*x+d)) ≤ (2:ℝ)^M*H*exp (-c*z) := by
  obtain ⟨D,c,hD,hc',h⟩ := major 1 hc
  obtain ⟨α,a,L,hα,ha,hL,k⟩ := minor hc
  let β := min α 1
  let r := min c (min a (1/D))
  have hr : 0<r := by unfold r; positivity
  refine ⟨β,r,1+2*L,by unfold β; positivity,hr,by positivity,?_⟩
  filter_upwards [h,k,eventually_ge_atTop 1] with M hm km hM
  intro A d z hA hd
  have hr₀ := Nat.cast_nonneg (α:=ℝ) M
  have hr₁ := Nat.cast_nonneg (α:=ℝ) z
  rw [mul_assoc]
  by_cases hz : D*log M ≤ z
  · have hA' : A ≤ 1*M := by
      exact_mod_cast (hA.trans (mul_le_mul_of_nonneg_right (min_le_right α 1) hr₀))
    apply (hm A d z hA' hd hz).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (b:=exp (-r*z))
    · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) hr₁)
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  apply (km A d z (hA.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hr₀)) hd).trans
  have ht : r ≤ min a (1/D) := min_le_right ..
  have h₁ := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (ht.trans (min_le_left ..))) hr₁)
  have h₂ : (1:ℝ)/M ≤ exp (-r*z) := by
    have h₃ : (1:ℝ)/D*z ≤ log M := by
      field_simp
      linarith only [hz]
    rw [one_div,← exp_log (by positivity : 0 < (M:ℝ)),←exp_neg]
    apply exp_le_exp.mpr
    linarith only [h₃,mul_le_mul_of_nonneg_right (ht.trans (min_le_right ..)) hr₁]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [exp_pos (-r*z),mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hL.le]

end Bounds.Wide
