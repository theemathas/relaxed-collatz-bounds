import Bounds.DensityDrift

/-! Explicit numerical upper and lower bounds in natural density. -/

namespace Bounds.Density.Drift
open Real Finset

theorem certified_mean : 1048576 * μ ≤ (418282:ℝ) := by
  simpa using (test_sound verified).sound (by decide)

theorem log_three_upper : log 3 < 1.098613 := by
  apply (log_lt_iff_lt_exp (by norm_num : (0:ℝ)<3)).mpr
  rw [show (1.098613:ℝ)=1+0.098613 by norm_num,exp_add]
  have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.098613) 6
  norm_num [sum_range_succ,Nat.factorial] at h
  nlinarith only [h,exp_one_gt_d9,mul_le_mul_of_nonneg_right exp_one_gt_d9.le
    (exp_pos 0.098613).le]

theorem certified_speed : speed < 5.488 := by
  apply (div_lt_iff₀ (drift_half μ_half)).mpr
  unfold drift
  linarith only [certified_mean,log_two_gt_d9,mul_le_mul_of_nonneg_left
    log_three_upper.le μ_nonneg]

theorem tau_upper : Rare 2 (fun x => 5.488 * log x < tau x) :=
  upper_of_speed certified_speed

end Bounds.Density.Drift

noncomputable section
namespace Bounds.Density
open Real Filter
open scoped Classical

theorem lower_tau_of_fast {C η : ℝ} (h : Rare 1 (Fast false C η)) :
    Rare 1 (fun x => tau x < C*log x) := by
  apply h.mono
  intro x hx
  by_cases hz : x = 0
  · simp [hz,tau] at hx
  obtain ⟨a,b,q,ha⟩ := steps_runs (tau_attained (by omega : 0<x))
  obtain ⟨e,hp⟩ := trace_of_runs q
  refine ⟨a,b,e,hp,by simp,?_⟩
  rw [← ha,Nat.cast_add] at hx
  exact hx

theorem log_three_lower : 1.0985 < log 3 := by
  have h := log_lt_log (by positivity : (0:ℝ)<2^84) (by norm_num : (2:ℝ)^84<3^53)
  rw [log_pow,log_pow] at h
  norm_num at h
  linarith only [h, log_two_gt_d9]

theorem entropy_test : log (22/5)*(47/160) + logZ (log (22/5)) 0 < 0 := by
  have he : logZ (log (22/5)) 0 = log (11/17) := by
    rw [logZ,partition,add_zero,exp_neg,exp_neg,exp_log (by norm_num),
      show (2:ℝ) = (↑(2:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log (by norm_num)]
    norm_num
  have hl := log_lt_log (by positivity : (0:ℝ)<(22/5)^47)
    (by norm_num : (22/5:ℝ)^47 < (17/11)^160)
  rw [log_pow,log_pow,show (17/11:ℝ)=(11/17)⁻¹ by norm_num,log_inv] at hl
  norm_num at hl
  rw [he]
  linarith only [hl]

theorem elementary_lower : Rare 1 (fun x => tau x < 3.49*log x) := by
  let p : ℝ := 47/160
  have hd : 0 < drift p := drift_half (by unfold p; norm_num)
  have ht := unlikely_of_pressure (log_pos (by norm_num : (1:ℝ)<22/5)) hd entropy_test
  have hp : 3.49*drift p < 1+p := by
    unfold drift p
    linarith only [log_three_lower,log_two_lt_d9]
  obtain ⟨_,_,h⟩ := lower_transfer (by norm_num) (by unfold p; norm_num)
    hd hp zero_lt_one ht
  exact lower_tau_of_fast h

end Bounds.Density
