import Bounds.LiftReturn

/-! Power losses from taking whole blocks, and a lower bound on
the comparison time so witnesses occur after the coupled state. -/
noncomputable section
namespace Bounds.Resample
open Finset Real Filter Tao
open scoped Classical

variable {N d b t s : ℕ} {ε : ℝ}

theorem span_gap (N b : ℕ) : N ≤ 2^b * span N b + 2^b * 2 := by
  have h : N / 2^b + 1 ≤ span N b + 2 := by unfold span; omega
  rw [←mul_add]
  apply le_trans _ (Nat.mul_le_mul_left _ h)
  by_contra! hg
  have : N/2^b + 1 ≤ N/2^b :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact hg.le)
  omega

theorem large (A : ℕ) : ∀ᶠ d : ℕ in atTop, 2*(d:ℝ)^A ≤ 2^d := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hn.eventually (Density.poly_exp A (show (0:ℝ)<2 by norm_num)
    (log_pos (show (1:ℝ)<2 by norm_num)))] with d h
  rwa [mul_comm (log 2),←log_pow,exp_log (by positivity)] at h

theorem span_good {A : ℕ} (hN : 2^(1000*d) ≤ N) (hd : 1 ≤ d)
    (hg : 2*(d:ℝ)^A ≤ 2^d) (hb : b < 30*d) :
    1-1/(d:ℝ)^A ≤ 2^b * (span N b:ℝ) / N := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have ht : (2:ℝ)^b * 2 * (d:ℝ)^A ≤ N := by
    rw [mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left hg (by positivity))
    rw [←pow_add]
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (show b+d ≤ 1000*d by omega)).trans hN
  have he : (N:ℝ) ≤ 2^b * (span N b:ℝ) + 2^b * 2 := by exact_mod_cast span_gap N b
  have hp : (0:ℝ)<d := by exact_mod_cast hd
  rw [le_div_iff₀ (by positivity),sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
  linarith only [he,(le_div_iff₀ (pow_pos hp A)).mpr ht]

theorem in_time (hN : 2^(1000*d) ≤ N) (hs : s ∈ good d ε)
    (ht : t ∈ good (9*d) ε) :
    (t:ℝ)+↑(9*d:ℕ) ≤ log (nextN N d s) / 10 := by
  have hs₁ := mem_range.mp (mem_filter.mp hs).1
  have ht₁ := mem_range.mp (mem_filter.mp ht).1
  have he : 2^(900*d) ≤ nextN N d s := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [←pow_add]
    exact le_trans ((Nat.pow_le_pow_right (by decide : 0<2)
      (show 900*d+s ≤ 1000*d by omega)).trans hN) (Nat.le_mul_of_pos_left _ (by positivity))
  have hh := log_le_log (by positivity : (0:ℝ)<2^(900*d))
    (by exact_mod_cast he : (2:ℝ)^(900*d) ≤ nextN N d s)
  rw [log_pow] at hh
  have h : (t:ℝ) < 27*d := by exact_mod_cast (show t < 27*d by omega)
  push_cast at hh ⊢
  linarith only [h,hh,Nat.cast_nonneg (α:=ℝ) d,
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) d)]

theorem high_scale : Tendsto scale atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [eventually_ge_atTop (2^(1000*M))] with N hN
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
  unfold scale
  omega

theorem high_size (N : ℕ) (hn : 0 < N) : 2^(1000*scale N) ≤ N := by
  apply le_trans _ (Nat.pow_log_le_self 2 hn.ne')
  apply Nat.pow_le_pow_right (by decide)
  unfold scale
  omega

end Bounds.Resample
