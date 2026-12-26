import Bounds.BasinPressureRestart

/-!
# Uniform additive pressure error for tilts bounded away from zero

Even after fixing the values of arbitrarily many low bits, the centered
log partition function of the optimum differs from length times the
pressure by at most a constant depending only on the tilt.
-/
noncomputable section
namespace Bounds.BasinMean
open Density Real Finset
open scoped Classical

variable {K m n : ℕ} {θ : ℝ}

theorem factor_pos (K : ℕ) (θ : ℝ) : 0 < factor K θ :=
  zero_lt_one.trans_le (factor_ge ..)

theorem pressure_add (hw : CrossingWindows K) (ht : 0 < θ) (i n : ℕ) :
    logMoment θ (i+n) ≤ logMoment θ i + (log (factor K θ) + logMoment θ n) := by
  unfold logMoment
  rw [←log_mul (factor_pos ..).ne' (positive ht.le _).ne',
    ←log_mul (positive ht.le _).ne' (mul_pos (factor_pos ..) (positive ht.le _)).ne']
  apply log_le_log (positive ht.le _)
  rw [moment,avg_split,moment,←avg_mul']
  apply avg_mono
  intro d
  simp_rw [←count_add,Nat.cast_add,mul_add,exp_add,avg_mul]
  exact mul_le_mul_of_nonneg_left (restart_upper hw ht i n d) (exp_pos _).le

theorem pressure_multiple (hw : CrossingWindows K) (ht : 0 < θ) (m n : ℕ) :
    m*logMoment θ n ≤ logMoment θ (m*n) ∧
    logMoment θ (m*n) ≤ m*(log (factor K θ)+logMoment θ n) := by
  induction m with
  | zero => simp [logMoment,moment,avg]
  | succ m ih =>
    rw [Nat.succ_mul]
    push_cast
    exact ⟨by linarith only [ih.1,log_super ht.le (m*n) n],
      by linarith only [ih.2,pressure_add hw ht (m*n) n]⟩

theorem pressure_finite (hw : CrossingWindows K) (ht : 0 < θ) (hn : 0 < n) :
    logMoment θ n ≤ n*pressure θ ∧ n*pressure θ ≤ log (factor K θ) + logMoment θ n := by
  refine ⟨by rw [mul_comm];exact (div_le_iff₀ (by positivity)).mp (logMoment_le ht.le hn),?_⟩
  rw [mul_comm,←le_div_iff₀ (by positivity)]
  apply ciSup_le
  intro m
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := (pressure_multiple hw ht n (m+1)).1
  rw [mul_comm n] at h
  have h' := h.trans (pressure_multiple hw ht (m+1) n).2
  push_cast at h'
  linarith only [h']

theorem bounded_restart_pressure :
    ∃ K : ℕ, ∀ θ : ℝ, 0 < θ → ∀ i n d : ℕ, 0 < n →
      |log (restartMoment θ i n d) - n*pressure θ| ≤ log (factor K θ) := by
  obtain ⟨K,hw⟩ := windows
  refine ⟨K,?_⟩
  intro θ ht i n d hn
  obtain ⟨hl,hu⟩ := pressure_finite hw ht hn
  have hx := positive ht.le n
  have hh := restart_lower ht.le i n d
  have hg := log_le_log (hx.trans_le hh) (restart_upper hw ht i n d)
  rw [log_mul (factor_pos ..).ne' hx.ne'] at hg
  unfold logMoment at hl hu
  exact abs_le.mpr ⟨by linarith only [hu,log_le_log hx hh],by linarith only [hl,hg]⟩

theorem bounded_pressure :
    ∃ K : ℕ, ∀ θ : ℝ, 0 < θ → ∀ n : ℕ, 0 < n →
      0 ≤ n*pressure θ - logMoment θ n ∧
      n*pressure θ - logMoment θ n ≤ log (factor K θ) := by
  obtain ⟨K,hw⟩ := windows
  exact ⟨K,fun _ ht _ hn =>
    ⟨sub_nonneg.mpr (pressure_finite hw ht hn).1,
      sub_le_iff_le_add.mpr (pressure_finite hw ht hn).2⟩⟩

#print axioms bounded_pressure
#print axioms bounded_restart_pressure
end Bounds.BasinMean
