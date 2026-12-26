import Bounds.BasinStep
import Bounds.BasinPhase

/-! Elementary estimates for the lengths of the resampled intervals. -/

noncomputable section
namespace Bounds.Basin
open Real Finset Resample
open scoped Classical

variable {d K T N M s : ℕ} {P : ℕ → Prop}

private theorem diff_ordered (P : ℕ → Prop) (hm : 0 < M) (h : M ≤ N) :
    freq P M ≤ freq P N + (log N - log M) := by
  have hn := hm.trans_le h
  have hl := log_le_sub_one_of_pos (by positivity : (0:ℝ) < M/N)
  rw [log_div (by positivity) (by positivity)] at hl
  have eh : freq P M * ((M:ℝ) / N) ≤ freq P N := by
    unfold freq
    rw [←mul_div_assoc,div_mul_cancel₀ _ (by positivity)]
    exact div_le_div_of_nonneg_right (Density.mass_mono h (fun _ _ he => he)) (by positivity)
  have hh : (M:ℝ)/N ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast h)
  linarith only [eh,hl,mul_le_of_le_one_right (sub_nonneg.mpr hh) (freq_le P M)]

theorem freq_log (P : ℕ → Prop) (hn : 0 < N) (hm : 0 < M) :
    freq P M ≤ freq P N + |log N - log M| := by
  rcases le_total M N with h|h
  · exact (diff_ordered P hm h).trans (by gcongr; exact le_abs_self _)
  linarith only [diff_ordered (fun x => ¬P x) hn h,freq_compl P hm,freq_compl P hn,
    neg_le_abs (log N-log M)]

theorem horizon (hK : 0 < K) (hT : 1 ≤ T) (hn : 2^(K*T) ≤ N) :
    ∃ d : ℕ, T ≤ d ∧ 2^(K*d) ≤ N ∧ (K:ℝ)*d/2 ≤ log N ∧ log N ≤ 2*K*d := by
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hn
  let d := Nat.log 2 N / K
  have hd : T ≤ d := (Nat.le_div_iff_mul_le hK).mpr (by
    rw [mul_comm]; exact Nat.le_log_of_pow_le (by decide) hn)
  have h₁ : 2^(K*d) ≤ N := (Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.mul_div_le _ _)).trans (Nat.pow_log_le_self 2 hp.ne')
  have h₂ : N ≤ 2^(2*K*d) := by
    apply (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le.trans
    apply Nat.pow_le_pow_right (by decide)
    have he : Nat.log 2 N < K*(d+1) := Nat.lt_mul_div_succ _ hK
    have hl : K ≤ K*d := Nat.le_mul_of_pos_right K (hT.trans hd)
    rw [mul_add,mul_one] at he
    rw [mul_assoc]
    omega
  have h₃ := log_le_log (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr h₁)
  have h₄ := log_le_log (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr h₂)
  push_cast at h₃ h₄
  rw [log_pow] at h₃ h₄
  push_cast at h₃ h₄
  have hl : 1/2 ≤ log 2 := by linarith only [log_two_gt_d9]
  have hu : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hz : 0 ≤ (K:ℝ)*d := by positivity
  exact ⟨d,hd,h₁,by linarith only [h₃,mul_le_mul_of_nonneg_left hl hz],
    by linarith only [h₄,mul_le_mul_of_nonneg_left hu hz]⟩

theorem next_pow (hN : 2^(1000*d) ≤ N) (hs : s ∈ good d (1/10)) :
    2^d ≤ nextN N d s := by
  have hs' := mem_range.mp (mem_filter.mp hs).1
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  rw [←pow_add]
  exact le_trans ((Nat.pow_le_pow_right (by decide : 0<2)
    (show d+s ≤ 1000*d by omega)).trans hN) (Nat.le_mul_of_pos_left _ (by positivity))

theorem next_large (hN : 2^(1000*d) ≤ N) (hs : s ∈ good d (1/10)) :
    d < nextN N d s := Nat.lt_two_pow_self.trans_le (next_pow hN hs)

theorem next_log (hN : 2^(1000*d) ≤ N) (hd : 0 < d) (hs : s ∈ good d (1/10)) :
    log (nextN N d s) ≤ log N + (d:ℝ)*log 3 - s*log 2 ∧
    log N + (d:ℝ)*log 3 - s*log 2 ≤ log (nextN N d s) + 1/(d:ℝ) := by
  let M := nextN N d s
  have hm : d < M := next_large hN hs
  have hp := hd.trans hm
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hl : (2:ℝ)^s * M ≤ 3^d*N := by exact_mod_cast Nat.mul_div_le (3^d*N) (2^s)
  have hu : (3:ℝ)^d * N < 2^s*(M+1:ℝ) := by
    exact_mod_cast Nat.lt_mul_div_succ (3^d*N) (by positivity : 0<2^s)
  have h₁ := log_le_log (by positivity) hl
  have h₂ := log_le_log (by positivity) hu.le
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow] at h₁ h₂
  have h₃ := log_le_sub_one_of_pos (by positivity : (0:ℝ)<((M:ℝ)+1)/M)
  rw [log_div (by positivity) (by positivity),add_div,div_self (by positivity)] at h₃
  have h₄ : 1/(M:ℝ) ≤ 1/(d:ℝ) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm.le)
  exact ⟨by change log M ≤ _;linarith only [h₁],by change _ ≤ log M+_;linarith only [h₂,h₃,h₄]⟩

theorem next_shrink (hN : 2^(1000*d) ≤ N) (hd : 1 ≤ d) (hs : s ∈ good d (1/10)) :
    log N - 4*d ≤ log (nextN N d s) ∧ log (nextN N d s) ≤ log N - d/10 := by
  have hi : (1:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hl,hu⟩ := next_log hN hd hs
  have h₀ : 1/(d:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hi
  have h₁ : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (mem_filter.mp hs).2).1 two_pos.le
  have h₃ := drift_bounds.1
  unfold drift at h₃
  have h₄ : (s:ℝ) < 3*d := by exact_mod_cast mem_range.mp (mem_filter.mp hs).1
  constructor
  · linarith only [hi,h₀,h₄,hu,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) s),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (log_nonneg (show (1:ℝ)≤3 by norm_num))]
  linarith only [hl,h₂,hi,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) d)]

end Bounds.Basin
