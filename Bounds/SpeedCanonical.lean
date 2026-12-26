import Bounds.SpeedCanonicalMean
import Bounds.SpeedCanonicalVerified
import Bounds.DensityNumerical

/-! A numerical lower bound using only the checked finite pressure
certificate, exact powers, and elementary logarithm inequalities. -/

namespace Bounds.SpeedCanonical
open Density Real

theorem lower_mean : 91 < 258 * μ := by
  have h := certified.bound (by norm_num) (by norm_num) (by norm_num)
  have ht := log_neg (by norm_num : (0:ℝ) < 43600/100000) (by norm_num)
  have hp := log_lt_log zero_lt_one
    (by rw [show (258:ℕ) = 129*2 by decide,pow_mul]
        norm_num : (1:ℝ) < (2*(67009/100000))^258 * (43600/100000)^91)
  rw [log_one,log_mul (by positivity) (by positivity),log_pow,log_pow] at hp
  norm_num only [Nat.cast_ofNat] at hp
  by_contra! h'
  linarith only [hp,h,mul_le_mul_of_nonpos_left h' ht.le]

theorem lower_speed : 4.425 < speed := by
  apply (lt_div_iff₀ (drift_half μ_half)).mpr
  unfold drift
  linarith only [lower_mean,log_two_lt_d9,
    mul_le_mul_of_nonneg_left log_three_lower.le μ_nonneg]

end Bounds.SpeedCanonical
