import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Uniform estimates on the rational function used for simultaneous
rational approximations to log(3/2) and log(4/3). -/

noncomputable section
namespace Bounds.Entropy.Logs
open Real

variable {x : ℝ}

def shape (x : ℝ) : ℝ := (x-2)^4*(x-3)^5*(x-4)^3 / x^5

private lemma max_middle {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t)^6 * t^5 ≤ (6/11:ℝ)^6 * (5/11:ℝ)^5 := by
  have hl : 1-t ≤ 6/11 * exp ((1-t)*11/6-1) := by
    linarith only [Real.add_one_le_exp ((1-t)*11/6-1)]
  have hr : t ≤ 5/11 * exp (t*11/5-1) := by
    linarith only [Real.add_one_le_exp (t*11/5-1)]
  refine (mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr ht') hl _)
    (pow_le_pow_left₀ ht hr _) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow,mul_pow,mul_mul_mul_comm,← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← Real.exp_add]
  push_cast
  rw [show 6*((1-t)*11/6-1)+5*(t*11/5-1)=0 by ring,exp_zero,mul_one]

lemma shape_bound (hx : 2 ≤ x) (hx' : x ≤ 4) : |shape x| ≤ 1/2^13 := by
  have hp : 0 < x := by linarith
  have hy : 0 ≤ 1-(x-3)^2 := by nlinarith only [hx,hx']
  have h₀ : (x-2)/x^5 ≤ 16/3125 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    linarith only [mul_nonneg (sq_nonneg (2*x-5))
      (show 0 ≤ 4*x^3+20*x^2+75*x+250 by positivity)]
  have h₁ : (1-(x-3)^2)^3 * |x-3|^5 ≤ 3/128 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,← pow_mul,← pow_mul,show 5*2=2*5 by decide,pow_mul |x-3| 2,sq_abs]
    exact (max_middle (sq_nonneg _) (by linarith only [hy])).trans (by norm_num)
  have he : shape x = -(((1-(x-3)^2)^3 * (x-3)^5)*((x-2)/x^5)) := by
    unfold shape
    ring
  rw [he,abs_neg,abs_mul,abs_mul,abs_pow,abs_of_nonneg hy,abs_pow,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hx) (by positivity))]
  exact (mul_le_mul h₁ h₀ (div_nonneg (sub_nonneg.mpr hx) (by positivity))
    (by norm_num)).trans (by norm_num)

lemma shape_left (hx : 2 ≤ x) (hx' : x ≤ 3) : 0 ≤ shape x := by
  have h : shape x = (x-2)^4*(3-x)^5*(4-x)^3 / x^5 := by unfold shape; ring
  rw [h]
  have := sub_nonneg.mpr hx
  have := sub_nonneg.mpr hx'
  have h₄ : 0 ≤ 4-x := by linarith
  have h₀ : 0 < x := by linarith
  positivity

lemma shape_right (hx : 3 ≤ x) (hx' : x ≤ 4) : shape x ≤ 0 := by
  have h : -shape x = (x-2)^4*(x-3)^5*(4-x)^3 / x^5 := by unfold shape; ring
  rw [←neg_nonneg,h]
  have h₂ : 0 ≤ x-2 := by linarith
  have h₃ := sub_nonneg.mpr hx
  have h₄ := sub_nonneg.mpr hx'
  have h₀ : 0 < x := by linarith
  positivity

lemma shape_big (hx : 13/4 ≤ x) (hx' : x ≤ 7/2) : shape x ≤ -(1/2^24) := by
  have h : -shape x = (x-2)^4*(x-3)^5*(4-x)^3 / x^5 := by unfold shape; ring
  have h₀ : 0 < x := by linarith
  rw [← neg_le_neg_iff,neg_neg,h]
  have h₂ : 1 ≤ x-2 := by linarith
  have h₃ : 1/4 ≤ x-3 := by linarith
  have h₄ : 1/2 ≤ 4-x := by linarith
  have h₅ : x ≤ 4 := by linarith
  calc
    _ ≤ 1^4*(1/4)^5*(1/2)^3 / (4:ℝ)^5 := by norm_num
    _ ≤ _ := by gcongr

end Bounds.Entropy.Logs
