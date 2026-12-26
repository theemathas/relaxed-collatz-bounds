import Bounds.EntropyLogExpand
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A common antiderivative for both logarithms. At 2, 3, and 4, the
nonlogarithmic part has denominator dividing any common multiple of
the first 7n positive integers. -/

noncomputable section
namespace Bounds.Entropy.Logs
open Finset Real

variable {n D : ℕ} {x : ℝ}

def primitive (k : ℤ) (x : ℝ) : ℝ :=
  if k = 0 then log x else x^k / (k:ℝ)

def antideriv (n : ℕ) (x : ℝ) : ℝ :=
  ∑ p : Terms n, (coef p:ℝ) * primitive (power p) x

def logCoeff (n : ℕ) : ℤ :=
  ∑ p : Terms n, if power p = 0 then coef p else 0

private lemma primitive_deriv (k : ℤ) (hx : 0 < x) :
    HasDerivAt (primitive k) (x^k/x) x := by
  by_cases hk : k = 0
  · simpa [primitive,hk] using Real.hasDerivAt_log hx.ne'
  have h := (hasDerivAt_zpow k x (.inl hx.ne')).div_const (k:ℝ)
  have he : (k:ℝ) * x^(k-1) / (k:ℝ) = x^k/x := by
    rw [zpow_sub₀ hx.ne',zpow_one,mul_div_cancel_left₀ _ (by exact_mod_cast hk)]
  rw [he] at h
  unfold primitive
  simpa [hk] using h

lemma antideriv_deriv (n : ℕ) (hx : 0 < x) :
    HasDerivAt (antideriv n) (shape x^n/x) x := by
  rw [← expansion hx n,div_eq_mul_inv,sum_mul]
  simp_rw [mul_assoc,←div_eq_mul_inv]
  exact HasDerivAt.fun_sum fun i _ => (primitive_deriv (power i) hx).const_mul (coef i:ℝ)

lemma logCoeff_size (n : ℕ) : |logCoeff n| ≤ (2:ℤ)^(27*n) := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans (coef_sum n))
  intro p _
  split
  · exact le_rfl
  · exact (abs_zero.trans_le (abs_nonneg _))

private lemma integral_power (p : Terms n) {k : ℕ} (hk : 0 < k) (hk' : k ∣ 12) :
    ∃ b : ℤ, (coef p:ℝ)*(k:ℝ)^(power p) = b := by
  rcases le_or_gt (5*n) (degree p) with hp|hp
  · refine ⟨coef p * (k:ℤ)^(degree p-5*n),?_⟩
    rw [power,←Nat.cast_sub hp,zpow_natCast]
    push_cast
    rfl
  have h₀ : (12:ℤ)^(5*n-degree p) ∣ coef p := by
    have h := reverse_coef p
    rw [show 5*n = (5*n-degree p) + degree p by omega,pow_add,
      mul_dvd_mul_iff_right (by positivity : (12:ℤ)^degree p ≠ 0)] at h
    exact h
  obtain ⟨b,hb⟩ := (pow_dvd_pow_of_dvd (show (k:ℤ) ∣ 12 by exact_mod_cast hk')
    (5*n-degree p)).trans h₀
  refine ⟨b,?_⟩
  rw [power,← neg_sub,← Nat.cast_sub hp.le,zpow_neg,zpow_natCast,hb]
  push_cast
  have hne : (k:ℝ)^(5*n-degree p) ≠ 0 := by positivity
  field_simp

private lemma integral_part (p : Terms n)
    (hd : ∀ j, 0 < j → j ≤ 7*n → j ∣ D) {k : ℕ} (hk : 0 < k) (hk' : k ∣ 12) :
    ∃ b : ℤ, (D:ℝ)*((coef p:ℝ)*primitive (power p) k -
      ((if power p = 0 then coef p else 0 : ℤ):ℝ)*log k) = b := by
  by_cases hp : power p = 0
  · exact ⟨0,by simp [hp,primitive]⟩
  obtain ⟨b,hb⟩ := integral_power p hk hk'
  have hd' : power p ∣ (D:ℤ) := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact hd _ (Int.natAbs_pos.mpr hp) (power_size p)
  obtain ⟨d,hd⟩ := hd'
  have hD : (D:ℝ) = (power p:ℝ)*d := by exact_mod_cast hd
  have hne : (power p:ℝ) ≠ 0 := by exact_mod_cast hp
  refine ⟨d*b,?_⟩
  rw [primitive,if_neg hp,if_neg hp,Int.cast_zero,zero_mul,sub_zero,
    ← mul_div_assoc,hb,hD,Int.cast_mul]
  field_simp

lemma endpoint (hd : ∀ j, 0 < j → j ≤ 7*n → j ∣ D) {k : ℕ}
    (hk : 0 < k) (hk' : k ∣ 12) :
    ∃ b : ℤ, (D:ℝ)*(antideriv n k - (logCoeff n:ℝ)*log k) = b := by
  choose a ha using (fun p : Terms n => integral_part p hd hk hk')
  refine ⟨∑ p : Terms n, a p,?_⟩
  rw [antideriv,logCoeff,Int.cast_sum,sum_mul,← sum_sub_distrib,mul_sum,Int.cast_sum]
  exact sum_congr rfl (fun p _ => ha p)

end Bounds.Entropy.Logs
