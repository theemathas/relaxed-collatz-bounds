import Bounds.EntropyLogShape
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Signed and absolute bounds on the two small linear forms, obtained
from the mean value theorem on subintervals of [2,4]. -/

noncomputable section
namespace Bounds.Entropy.Logs
open Real

variable {n : ℕ} {x y : ℝ} {f : ℝ → ℝ}

private lemma slope (h : ∀ t : ℝ, 0 < t → HasDerivAt f (shape t ^ n / t) t)
    (hx : 0 < x) (hy : x < y) :
    ∃ t, x < t ∧ t < y ∧ f y - f x = shape t ^ n / t * (y-x) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (fun t => shape t ^ n / t) hy
    (fun z hz => (h z (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => h z (hx.trans hz.1))
  exact ⟨t,ht.1,ht.2,((eq_div_iff (sub_pos.mpr hy).ne').mp he).symm⟩

private lemma upper (h : ∀ t : ℝ, 0 < t → HasDerivAt f (shape t ^ n / t) t)
    (hx : 2 ≤ x) (hy : x+1 = y) (hy' : y ≤ 4) :
    |f y - f x| * 2^(13*n) ≤ 1 := by
  obtain ⟨t,h₁,h₂,he⟩ := slope h (by linarith : 0 < x) (show x < y by linarith)
  have ht : 1 ≤ t := by linarith
  rw [he,show y-x=1 by linarith,mul_one,abs_div,abs_pow,abs_of_pos (by linarith : 0 < t),
    pow_mul]
  refine (mul_le_mul_of_nonneg_right
    ((div_le_self (by positivity) ht).trans
      (pow_le_pow_left₀ (abs_nonneg _) (shape_bound (by linarith) (by linarith)) _))
    (by positivity)).trans_eq ?_
  rw [←mul_pow,one_div,inv_mul_cancel₀ (by norm_num),one_pow]

private lemma decreasing (h : ∀ t : ℝ, 0 < t → HasDerivAt f (shape t ^ n / t) t)
    (hn : Odd n) (hx : 3 ≤ x) (hy : x < y) (hy' : y ≤ 4) : f y ≤ f x := by
  obtain ⟨t,h₁,h₂,he⟩ := slope h (by linarith : 0 < x) hy
  have hz := shape_right (hx.trans h₁.le) (h₂.le.trans hy')
  have hp : shape t ^ n ≤ 0 := by
    have hq := pow_nonneg (neg_nonneg.mpr hz) n
    rwa [hn.neg_pow,neg_nonneg] at hq
  apply sub_nonpos.mp
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg hp (by linarith)) (by linarith)

private lemma lower (h : ∀ t : ℝ, 0 < t → HasDerivAt f (shape t ^ n / t) t)
    (hn : Odd n) : 1 ≤ (f 3 - f 4) * 2^(24*n + 4) := by
  have hL := decreasing h hn (le_refl 3) (show (3:ℝ) < 13/4 by norm_num) (by norm_num)
  have hR := decreasing h hn (by norm_num) (show (7/2:ℝ) < 4 by norm_num) le_rfl
  obtain ⟨t,h₁,h₂,he⟩ := slope h (show (0:ℝ) < 13/4 by norm_num)
    (show (13/4:ℝ) < 7/2 by norm_num)
  have hz := neg_le_neg (shape_big h₁.le h₂.le)
  rw [neg_neg] at hz
  have ht : 0 < t := by linarith
  have hp : 1 ≤ -(shape t ^ n) * 2^(24*n) := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2^24) hz n
    rw [hn.neg_pow,div_pow,one_pow,←pow_mul] at hh
    exact (div_le_iff₀ (by positivity)).mp hh
  have hq : 1 ≤ (f (13/4) - f (7/2)) * 2^(24*n + 4) := by
    rw [←neg_sub,he,pow_add]
    field_simp
    linarith only [hp,h₂]
  exact hq.trans (mul_le_mul_of_nonneg_right (by linarith only [hL,hR]) (by positivity))

theorem mean_bounds (h : ∀ t : ℝ, 0 < t → HasDerivAt f (shape t ^ n / t) t)
    (hn : Odd n) :
    0 ≤ f 3 - f 2 ∧ (f 3 - f 2)*2^(13*n) ≤ 1 ∧
    1 ≤ (f 3 - f 4)*2^(24*n+4) ∧ (f 3 - f 4)*2^(13*n) ≤ 1 := by
  obtain ⟨t,h₁,h₂,he⟩ := slope h (show (0:ℝ) < 2 by norm_num)
    (show (2:ℝ) < 3 by norm_num)
  have hl := upper h (le_refl 2) (show (2:ℝ)+1=3 by norm_num) (by norm_num)
  have hr := upper h (by norm_num) (show (3:ℝ)+1=4 by norm_num) le_rfl
  rw [abs_sub_comm] at hr
  refine ⟨?_,(mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans hl,
    lower h hn,(mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans hr⟩
  rw [he]
  have := shape_left h₁.le h₂.le
  have ht : 0 < t := by linarith
  positivity

end Bounds.Entropy.Logs
