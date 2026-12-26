import Bounds.LadderNormalJump
import Bounds.EntropyGeometric

/-!
# Uniform Fourier error for odd inputs

The fixed finite base of the induction is handled by continuity at the
origin. Two kinds of slack handle the rest, one proportional to the
drop in scale and one proportional to the increase in reciprocal scale.
-/

noncomputable section
namespace Bounds.Normal
open Real Finset Variable Plan Filter Clock Resample
open scoped Classical Topology

variable {N R d : ℕ} {η t : ℝ}

theorem small (hη : 0 < η) (R N : ℕ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ n : ℕ, n<N → 0<n →
      ‖odd n R t-model (log n) t‖ ≤ η/2 := by
  induction N with
  | zero => exact Eventually.of_forall fun _ _ h => (Nat.not_lt_zero _ h).elim
  | succ N ih =>
    have h : ∀ᶠ t : ℝ in 𝓝 0, 0<N → ‖odd N R t-model (log N) t‖ ≤ η/2 := by
      by_cases hn : 0<N
      · have hc : Continuous (fun t => ‖odd N R t-model (log N) t‖) :=
          ((cont _ _).sub (cont_model _)).norm
        have hl : ‖odd N R 0-model (log N) 0‖ < η/2 := by
          rw [odd,mean_zero _ hn,model_zero,sub_self,norm_zero]
          positivity
        filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hl)] with t ht _
        exact le_of_lt ht
      exact Eventually.of_forall fun _ h => (hn h).elim
    filter_upwards [h,ih] with t ht hi n hn hp
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hh|hh
    · exact hi n hh hp
    subst n
    exact ht hp

theorem tiny (hη : 0 < η) : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ η := by
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hη] with t ht
  simpa only [Real.dist_eq,sub_zero] using (Metric.mem_ball.mp ht).le

theorem geometric : Geometric := Resample.geometric_fourier Plan.ep

theorem local_odd (hr : 1≤R) (hη : 0<η) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ N : ℕ, 0<N →
      ‖odd N R t-model (log N) t‖ ≤ η*(1+t^2*log N) := by
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1
    (high_scale.eventually
      ((eventually_ge_atTop (10^12)).and
        (((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
          (eventually_ge_atTop (2/η))).and (jump geometric hr hη))))
  filter_upwards [small hη R N₀,tiny (show (0:ℝ)<1/31 by norm_num),
    tiny (show 0<η/10^12 by positivity)] with t hb ht ht' N hn
  have hl := Density.log_nat_nonneg N
  suffices hh : ‖odd N R t-model (log N) t‖ ≤
      η*(1+t^2*log N)-min (η/2) (1/(1+log N)) by
    exact hh.trans (sub_le_self _ (le_min (by positivity) (by positivity)))
  clear hl
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rcases lt_or_ge N N₀ with h|h
    · have hl := Density.log_nat_nonneg N
      linarith only [hb N h hn,min_le_left (η/2) (1/(1+log N)),
        mul_nonneg hη.le (mul_nonneg (sq_nonneg t) hl)]
    obtain ⟨hd,hd',hj⟩ := hN₀ N h
    let d := Resample.scale N
    have hd₀ : 10^12 ≤ (d:ℝ) := by exact_mod_cast hd
    have hd₁ : 1 ≤ d := by unfold d;omega
    have sz := sized hn hd₁
    let H := η*(1+t^2*log N)-1/(1+log N)-10^6/(d:ℝ)^3-(η/200)*d*t^2
    have hs (s : ℕ) (h : s ∈ times d) :
        ‖odd (nextN N d s) R t-model (log (nextN N d s)) t‖ ≤ H := by
      have hh := Clock.step sz (le_refl ε) h rfl
      have hc := ih _ hh.lt hh.hm
      have hml := hh.pos
      have hn' : 2/η ≤ 1+log (nextN N d s) := by
        change 2/η ≤ (d:ℝ) at hd'
        linarith only [hh.lo,hh.low,hd',hd₀]
      have hsmall : 1/(1+log (nextN N d s)) ≤ η/2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [(div_le_iff₀ hη).mp hn']
      rw [min_eq_right hsmall] at hc
      have hdrop : (d:ℝ)/200 ≤ log N-log (nextN N d s) :=
        by linarith only [hh.lo,hh.high]
      unfold H
      linarith only [hc,gap hh hd₀,
        mul_le_mul_of_nonneg_left hdrop (mul_nonneg hη.le (sq_nonneg t))]
    have hm : 2*d ∈ times d := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
      push_cast
      rw [sub_self,abs_zero]
      exact mul_nonneg Plan.ep.le (Nat.cast_nonneg _)
    have hH := (norm_nonneg _).trans (hs _ hm)
    have hc := hj N sz t ht ht' H hH hs
    unfold H at hc
    linarith only [hc,min_le_right (η/2) (1/(1+log N))]

#print axioms local_odd
end Bounds.Normal
