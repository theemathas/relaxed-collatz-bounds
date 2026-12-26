import Bounds.ProgressionUniform
import Bounds.LadderPriceLog

/-! Worst-case obstructions for paths with any sublinear exception budget. -/
noncomputable section
namespace Bounds.Progression
open Density Filter Real
open scoped Topology

variable {E : ℕ → ℝ} {C ρ : ℝ}

theorem constrained (_hr : 0 ≤ ρ) (hc : C < Budget.curve ρ+extra) :
    ∃ᶠ x : ℕ in atTop, 2 ≤ x ∧ ∀ a b e, Trace x a b 1 e → (e:ℝ) ≤ ρ*log x →
      C*log x < (a:ℝ)+b := by
  let δ := (Budget.curve ρ+extra-C)/2
  have hd : 0 < δ := half_pos (sub_pos.mpr hc)
  apply (frontier hd).mono
  intro x hx
  refine ⟨hx.1,fun a b e q he => ?_⟩
  have hl : 0 < log x := log_pos (by exact_mod_cast hx.1)
  have h := Budget.curve_anti (div_nonneg (Nat.cast_nonneg _) hl.le) ((div_le_iff₀ hl).mpr he)
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ hl) (hx.2 _ _ _ q)
  change C < Budget.curve (e/log x)+extra-δ
  unfold δ
  linarith only [hc,h]

theorem sublinear (hs : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop, E x ≤ η*log x)
    (hc : C < 3/log (4/3)+extra) :
    ∃ᶠ x : ℕ in atTop, 2 ≤ x ∧ ∀ a b e, Trace x a b 1 e → (e:ℝ) ≤ E x →
      C*log x < (a:ℝ)+b := by
  have hh := Budget.limit_zero.eventually (lt_mem_nhds (show C-extra < 3/log (4/3) by linarith))
  have hp' : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  obtain ⟨η,hp,h⟩ := (hp'.and hh).exists
  have hb := constrained hp.le (show C < Budget.curve η+extra by linarith)
  exact (hb.and_eventually (hs η hp)).mono fun x hx =>
    ⟨hx.1.1,fun _ _ _ q he => hx.1.2 _ _ _ q (he.trans hx.2)⟩

theorem benchmark : 12.781 < 3/log (4/3)+extra := by
  have h₁ : 1.44269 < 1/log 2 := (lt_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
    (by linarith only [log_two_lt_d9])
  have h₂ : 0.91023 < 1/log 3 := (lt_div_iff₀ (log_pos (by norm_num : (1:ℝ)<3))).mpr
    (by linarith only [Drift.log_three_upper])
  have h₃ : 10.4281 < 3/log (4/3) := by
    rw [lt_div_iff₀ (log_pos (by norm_num : (1:ℝ)<4/3))]
    have h := Price.Certificate.fourThirds.right 4
    norm_num [Price.Certificate.long,Price.Certificate.short,Finset.sum_range_succ] at h
    linarith only [h]
  unfold extra
  linarith only [h₁,h₂,h₃]

theorem sublinear_explicit (hs : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop, E x ≤ η*log x) :
    ∃ᶠ x : ℕ in atTop, 2 ≤ x ∧ ∀ a b e, Trace x a b 1 e → (e:ℝ) ≤ E x →
      12.781*log x < (a:ℝ)+b := sublinear hs benchmark

end Bounds.Progression
