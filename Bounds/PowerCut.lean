import Bounds.PowerShort

/-! A uniform estimate up to a scale exponential in the target
bit length. This step uses no residue mixing. -/
noncomputable section
namespace Bounds.Resample
open Real Filter Finset Density
open scoped Classical

variable {C D δ c : ℝ} {h N z : ℕ}

theorem low_size (hc : benchmark < C) (hz : 10000*h ≤ z)
    (hf : 0 < fail C z N) :
    2^(1000*h) ≤ N := by
  have hn : 0 < N := by
    by_contra! hn
    simp [fail,Nat.eq_zero_of_le_zero hn] at hf
  have hu : z+1 ≤ 4000*(scale N+1) := by exact_mod_cast fail_size hc hf
  exact le_trans (Nat.pow_le_pow_right (by decide) (show 1000*h ≤ 1000*scale N by omega))
    (high_size N hn)

theorem log_small (hn : 0 < N) : log (2*N:ℕ) ≤ 1002*(scale N + 1 : ℝ) := by
  have he : 2*N ≤ 2^(Nat.log 2 N + 2) := by
    rw [show Nat.log 2 N + 2 = Nat.log 2 N + 1 + 1 by omega,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide) N).le
  have hh := log_le_log (by positivity : 0 < (↑(2*N:ℕ):ℝ))
    (by exact_mod_cast he : (↑(2*N:ℕ):ℝ) ≤ 2^(Nat.log 2 N + 2))
  rw [log_pow] at hh
  apply hh.trans
  refine le_trans (mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9])) ?_
  exact_mod_cast (show Nat.log 2 N + 2 ≤ 1002*(scale N+1) by unfold scale; omega)

theorem clock_fit (hd : D < C) (hN : 2^(1000*h) ≤ N)
    (hd₀ : D/(C-D) ≤ h) : D*log (2*N:ℕ) ≤ C*log N := by
  have hp : (0:ℝ) < log 2 := log_pos (by norm_num)
  have hl : 2^h ≤ N :=
    le_trans (Nat.pow_le_pow_right (by decide) (show h ≤ 1000*h by omega)) hN
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hl
  have hh := log_le_log (by positivity : (0:ℝ)<2^h) (by exact_mod_cast hl : (2:ℝ)^h ≤ N)
  rw [log_pow] at hh
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
  have he := (div_le_iff₀ (sub_pos.mpr hd)).mp hd₀
  linarith only [mul_le_mul_of_nonneg_right he hp.le,
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hd.le)]

theorem cutoff (hd : 0 < D) (hn : 0 < N)
    (hl : (scale N:ℝ) ≤ exp (c*h))
    (he : 2004*D+1 ≤ exp (c*h)) :
    D*log (2*N:ℕ)+1 ≤ exp (2*c*h) := by
  have hf : 1 ≤ exp (c*h) := by linarith only [hd,he]
  calc
    _ ≤ D*(1002*(exp (c*h)+exp (c*h))) + 1 :=
      add_le_add_left (mul_le_mul_of_nonneg_left ((log_small hn).trans
        (mul_le_mul_of_nonneg_left (add_le_add hl hf) (by norm_num))) hd.le) _
    _ ≤ (2004*D+1)*exp (c*h) := by linarith only [hf]
    _ ≤ exp (c*h)*exp (c*h) := mul_le_mul_of_nonneg_right he (exp_pos _).le
    _ = _ := by rw [←exp_add]; congr 1; ring

theorem power_budget (hl : 2*c ≤ log 2) (h : ℕ) : exp (2*c*h) ≤ (2:ℝ)^h := by
  rw [← exp_log (by positivity : (0:ℝ)<2^h),log_pow,exp_le_exp,mul_comm (2*c)]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

theorem absorb {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ exp (2*c*h))
    (hl : 2*c ≤ log 2) (hk : 7*c ≤ δ^2/2) :
    2/(2:ℝ)^h + 8*t^3*exp (-(δ^2/2)*h) ≤ 10*exp (-c*h) := by
  have hc : 1/(2:ℝ)^h ≤ exp (-c*h) := by
    rw [neg_mul,exp_neg,←one_div]
    apply one_div_le_one_div_of_le (exp_pos _)
    rw [←exp_log (by positivity : (0:ℝ)<2^h),log_pow,exp_le_exp,mul_comm c]
    exact mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (by positivity)
  have he : t^3*exp (-(δ^2/2)*h) ≤ exp (-c*h) := by
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hh 3) (exp_pos _).le)
    rw [←exp_nat_mul,←exp_add,exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) h)]
  rw [show 2/(2:ℝ)^h = 2*(1/2^h) by ring]
  linarith only [he,hc]

end Bounds.Resample
