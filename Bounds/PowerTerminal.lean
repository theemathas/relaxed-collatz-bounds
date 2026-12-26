import Bounds.PowerCut

/-! Terminal estimate in the two-scale argument. -/
noncomputable section
namespace Bounds.Resample
open Real Filter Density

variable {C : ℝ}

theorem terminal_power (hc : benchmark < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℕ in atTop, ∀ z N : ℕ,
      10000*h ≤ z → (scale N:ℝ) ≤ exp (c*h) →
        fail C z N ≤ 10 * exp (-c*h) := by
  obtain ⟨D,hd,hD⟩ := exists_between hc
  obtain ⟨δ,hδ,hp⟩ := choose_margin hd
  have hd₁ := benchmark_pos.trans hd
  let c := min (log 2 / 2) (δ^2/14)
  have h₀ : 0 < c := lt_min (by exact div_pos (log_pos (by norm_num)) (by norm_num)) (by positivity)
  have h₁ : 2*c ≤ log 2 := by unfold c; linarith only [min_le_left (log 2 / 2) (δ^2/14)]
  have h₂ : 7*c ≤ δ^2/2 := by unfold c; linarith only [min_le_right (log 2 / 2) (δ^2/14)]
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hg := tendsto_exp_atTop.comp (ht.const_mul_atTop h₀)
  refine ⟨c,h₀,?_⟩
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop (D*log 2)),
    ht.eventually (eventually_ge_atTop (D/(C-D))),hg.eventually (eventually_ge_atTop (2004*D+1))]
    with h hh h₃ h₄ h₅ z N hz hl
  rcases le_or_gt (fail C z N) 0 with hn|hf
  · exact hn.trans (by positivity)
  have hN := low_size hc hz hf
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hu := cutoff hd₁ hn hl h₅
  have ht' : D*log (2*N:ℕ) ≤ (2:ℝ)^h := by linarith only [hu,power_budget h₁ h]
  have hp' : 0 ≤ log (2*N:ℕ) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega))
  exact le_trans (terminal_count hd₁ hδ.le hp h₃ hh hN (by omega) (clock_fit hD hN h₄) ht')
    (absorb (by positivity) hu h₁ h₂)

/-- Charge an error K/d² to a fall in scale, with the potential
capped once the terminal regime is reached. -/
theorem charge {x y E K : ℝ} (hx : 1 ≤ x) (hl : y+1 ≤ x)
    (he : 0 < E) (hE : E ≤ x) (hk : 0 < K) :
    K / x^2 + 2*K / max E (x+1) ≤ 2*K / max E (y+1) := by
  have hp : 0 < x := by linarith
  rw [max_eq_right (by linarith : E ≤ x + 1)]
  apply le_trans (b:=2*K/x)
  · field_simp
    linarith [mul_le_mul_of_nonneg_right hx hk.le]
  exact div_le_div_of_nonneg_left (by positivity) (lt_max_of_lt_left he) (max_le hE hl)

end Bounds.Resample
