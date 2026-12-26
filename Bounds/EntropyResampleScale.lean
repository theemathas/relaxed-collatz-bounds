import Bounds.ScaleInput

/-! Floor estimates for ordinary resampling, with a fixed relative tolerance
in the number of divisions. The time window propagates through every good
transition. The integer scale decreases by at least one for large inputs. -/

noncomputable section
namespace Bounds.Resample
open Finset Real Filter
open scoped Classical

theorem benchmark_time {C : ℝ} (hc : Density.benchmark < C) : 1 ≤ C * log 2 := by
  have h1 : 3 < C * log (4/3) :=
    (div_lt_iff₀ (log_pos (by norm_num : (1:ℝ)<4/3))).mp hc
  exact (le_trans (by norm_num : (1:ℝ) ≤ 3) h1.le).trans
    (mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (by norm_num))
      (Density.benchmark_pos.trans hc).le)

private theorem margin {C : ℝ} (hc : Density.benchmark < C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℕ, ∀ s ∈ good d ε,
      (d:ℝ) + s ≤ C * (s * log 2 - d * log 3) := by
  have h1 : 3 < C * log (4/3) :=
    (div_lt_iff₀ (log_pos (by norm_num : (1:ℝ)<4/3))).mp hc
  have h2 : 0 < 1 + C * log 2 := by linarith only [benchmark_time hc]
  let ε := (C * log (4/3) - 3) / (1 + C * log 2)
  have he : ε * (1 + C * log 2) = C * log (4/3) - 3 := div_mul_cancel₀ _ h2.ne'
  refine ⟨ε, div_pos (by linarith only [h1]) h2, ?_⟩
  rw [Density.log_four_thirds] at he
  intro d s hs
  obtain ⟨hl,hr⟩ := abs_le.mp (mem_filter.mp hs).2
  have hm := mul_le_mul_of_nonneg_left hl (zero_le_one.trans (benchmark_time hc))
  linarith only [hm, hr, congrArg (fun y : ℝ => y*d) he]

private theorem next_logs {N d s : ℕ} (hn : 0 < N) (hs : s ≤ Nat.log 2 N) :
    0 < nextN N d s ∧
    log (nextN N d s) ≤ log N + (d:ℝ) * log 3 - s * log 2 ∧
    log N ≤ log (nextN N d s) + ((s:ℝ)+1) * log 2 := by
  let H := nextN N d s
  have h₂ : 2 ^ s ≤ N :=
    (Nat.pow_le_pow_right (by decide) hs).trans (Nat.pow_log_le_self _ hn.ne')
  have hn3 : N ≤ 3^d * N := Nat.le_mul_of_pos_left N (by positivity)
  have hh : 0 < H := (Nat.one_le_div_iff (by positivity : 0 < 2^s)).mpr (h₂.trans hn3)
  refine ⟨hh, ?_, ?_⟩
  · have h : (2:ℝ)^s * H ≤ 3^d * N := by
      exact_mod_cast (Nat.mul_div_le (3^d*N) (2^s))
    have he := log_le_log (by positivity) h
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow] at he
    linarith only [he]
  · have h : N ≤ 2^(s+1) * H := by
      refine hn3.trans ((Nat.lt_mul_div_succ (3^d*N) (by positivity : 0 < 2^s)).le.trans ?_)
      rw [pow_succ,mul_assoc]
      exact Nat.mul_le_mul_left _ (show H + 1 ≤ 2 * H by omega)
    have hr : (N:ℝ) ≤ 2^(s+1) * H := by exact_mod_cast h
    have he := log_le_log (by positivity) hr
    rw [log_mul (by positivity) (by positivity), log_pow] at he
    push_cast at he
    linarith only [he]


/-- All sufficiently large scales admit the same tolerance ε. -/
theorem eventual_move {C : ℝ} (hc : Density.benchmark < C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop, 0 < scale N ∧
      ∀ s ∈ good (scale N) ε, Move C N (scale N) s ∧
        scale (nextN N (scale N) s) < scale N := by
  have h0 := Density.benchmark_pos.trans hc
  obtain ⟨ε,hε,he⟩ := margin hc
  obtain ⟨K,hK⟩ := exists_nat_gt (1000 * C)
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ (1000*K) : ℕ)] with N hN
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  let d := scale N
  have hk : K ≤ d := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
    unfold d scale
    omega
  have hd : 1000*C < d := hK.trans_le (Nat.cast_le.mpr hk)
  have hd0 : (0:ℝ) < d := lt_trans (by positivity) hd
  have hd1 : 0 < d := by exact_mod_cast hd0
  refine ⟨hd1, ?_⟩
  intro s hs
  have hs3 : s < 3 * d := mem_range.mp (mem_filter.mp hs).1
  have hs' : s ≤ Nat.log 2 N := by unfold d scale at hs3; omega
  let H := nextN N d s
  obtain ⟨hh,h₁,h₂⟩ := next_logs (d := d) hn hs'
  have ht : (d:ℝ) + s ≤ C * (log N - log H) :=
    (he d s hs).trans (mul_le_mul_of_nonneg_left (by unfold H; linarith only [h₁]) h0.le)
  constructor
  · intro t ht₁ ht₂
    constructor
    · have hs0 := Nat.cast_nonneg (α := ℝ) s
      have h := mul_le_mul_of_nonneg_left
        (show log 2 ≤ 1 by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
        (show 0 ≤ (s:ℝ)+1 by positivity)
      have hm : (1:ℝ) ≤ d := by exact_mod_cast hd1
      linarith only [ht₁,h,h₂,hm,hs0]
    · linarith only [ht₂,ht]
  · have h₃ : H * 2^1000 ≤ N := by
      suffices hr : (H:ℝ) * 2^1000 ≤ N by exact_mod_cast hr
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity), log_pow]
      push_cast
      have h : log 2 ≤ 1 := by
        linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      have hd' : 1000 ≤ log N - log H := by
        apply le_of_mul_le_mul_left _ h0
        linarith only [ht,hd,Nat.cast_nonneg (α := ℝ) s]
      linarith only [h,hd']
    have h₄ : 2 ^ (Nat.log 2 H + 1000) ≤ N := by
      rw [pow_add]
      exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ hh.ne')).trans h₃
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) h₄
    change Nat.log 2 H / 1000 < Nat.log 2 N / 1000
    omega

end Bounds.Resample
