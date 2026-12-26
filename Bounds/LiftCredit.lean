import Bounds.LiftScale

/-! In a complete clock window, successes plus failures fill the
available blocks up to an arbitrarily small power loss. -/
noncomputable section
namespace Bounds.Resample
open Finset Real Filter Tao
open scoped Classical

variable {N d s z A : ℕ} {ε C : ℝ}

def Full (m : ℕ) (ε δ : ℝ) :=
  1 - δ ≤ ∑ s ∈ good m ε, prob m s

theorem deficit (N d s z : ℕ) (C ε : ℝ) (hN : 2^(1000*d) ≤ N)
    (hd : 1 ≤ d) (hg : 2*(d:ℝ)^A ≤ 2^d) (hs : s ∈ good d ε)
    (ht : Full (9*d) ε (1/(d:ℝ)^A)) :
    1 - 2/(d:ℝ)^A ≤ credit N d (9*d) z C (good (9*d) ε) s +
                      lost N d (9*d) z C (good (9*d) ε) s := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hu := clock_upper (9*d) ε
  unfold credit lost
  rw [←sum_add_distrib]
  have hm : ∀ t ∈ good (9*d) ε, s+t < 30*d := by
    intro t ht
    have := mem_range.mp (mem_filter.mp hs).1
    have := mem_range.mp (mem_filter.mp ht).1
    omega
  let T := good (9*d) ε
  apply le_trans (b:=(∑ t ∈ T, prob (9*d) t) * (1-1/(d:ℝ)^A))
  · rw [show 2/(d:ℝ)^A = 2*(1/(d:ℝ)^A) by ring]
    change (∑ t ∈ T, prob (9*d) t) ≤ 1 at hu
    change 1-1/(d:ℝ)^A ≤ ∑ t ∈ T, prob (9*d) t at ht
    linarith only [ht,mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1/(d:ℝ)^A)]
  rw [sum_mul]
  refine sum_le_sum fun t h => ?_
  rw [total hn]
  exact mul_le_mul_of_nonneg_left (span_good hN hd hg (hm t h)) (prob_nn ..)

theorem pass (hN : 2^(1000*d) ≤ N) (hd : 1 ≤ d)
    (hg : 2*(d:ℝ)^A ≤ 2^d) (hs : s ∈ good d ε)
    (ht : Full (9*d) ε (1/(d:ℝ)^A)) (h : Move C N d s) :
    1 - 2/(d:ℝ)^A - fail C z (nextN N d s) ≤
      credit N d (9*d) z C (good (9*d) ε) s := by
  apply sub_le_iff_le_add.mpr
  exact le_trans (deficit N d s z C ε hN hd hg hs ht)
    (add_le_add_right (lost_le (by omega) h (fun _ ht => in_time hN hs ht)) _)

theorem full (A : ℕ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, Full d ε (1/(d:ℝ)^A) ∧ Full (9*d) ε (1/(d:ℝ)^A) := by
  obtain ⟨m,h⟩ := eventually_atTop.1 (clock_tail A hε)
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 1] with d hd hd'
  have h₁ := h d hd
  have h₂ := h (9*d) (by omega)
  rw [zpow_neg,zpow_natCast,←one_div] at h₁ h₂
  refine ⟨h₁,le_trans (sub_le_sub_left ?_ _) h₂⟩
  have hp : (0:ℝ)<d := by exact_mod_cast hd'
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hp.le (by push_cast; linarith) _)

end Bounds.Resample
