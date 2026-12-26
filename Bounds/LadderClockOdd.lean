import Bounds.LadderClockScale
import Bounds.OrbitLevel

/-!
# Ordinary clock upper deviations at odd inputs

Over the full sequence of resampling steps the product u² log N
is preserved. The large-deviation costs and the Fourier error form
two telescoping bounds.
-/

noncomputable section
namespace Bounds.Clock
open Real Density Resample Finset Filter

theorem advance :
    ∃ U B : ℝ, 10^7 ≤ U ∧ 0 < B ∧ ∀ (N z : ℕ) (u : ℝ),
      U ≤ u → 10^12*u ≤ log N →
      ∃ (M : ℕ) (v : ℝ), M < N ∧ U ≤ v ∧ v ≤ log M ∧ v^2*log M = u^2*log N ∧
        fail (price N u) z N + B/(log N)^3 + 4*exp (-v) ≤
        fail (price M v) z M + B/(log M)^3 + 4*exp (-u) := by
  obtain ⟨D,hD,h⟩ := Tao.joint 4
  have he : ∀ᶠ N : ℕ in atTop, Size N (scale N) ∧
      2*(scale N:ℝ)^3 ≤ 2^(scale N) ∧ Full (9*scale N) 1 (1/(scale N:ℝ)^3) := by
    filter_upwards [eventually_ge_atTop 1,high_scale.eventually (eventually_ge_atTop 1),
      high_scale.eventually (large 3),high_scale.eventually (Resample.full 3 zero_lt_one)]
      with N hn hd hg ht
    exact ⟨sized hn hd,hg,ht.2⟩
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 he
  let B := 2+30*D/9^4
  have hB : 0 < B := by unfold B;positivity
  refine ⟨N₀+10^7,10^16*B,le_add_of_nonneg_left (by positivity),by positivity,?_⟩
  intro N z u hu hl
  have hu' : 10^7 ≤ u := by linarith only [hu,Nat.cast_nonneg (α:=ℝ) N₀]
  have hn : 0 < N := by
    by_contra! h'
    rw [Nat.eq_zero_of_le_zero h',Nat.cast_zero,log_zero] at hl
    linarith only [hu',hl]
  obtain ⟨sz,hg,ht⟩ := hN₀ N (by
    apply Nat.cast_le (α:=ℝ) |>.mp
    linarith only [hu',hu,hl,log_le_sub_one_of_pos (Nat.cast_pos.mpr hn)])
  let d := scale N
  have hd : 0 < (d:ℝ) := by exact_mod_cast sz.hd
  have ht₀ : 0 < u := by linarith only [hu']
  have h₀ := tolerance sz hl
  have ht₁ : 0 < √(u/d) := by positivity
  have hf : Full d (6*√(u/d)) (2*exp (-u)) := by
    have hc := Clock.full d ht₁ (by exact le_trans h₀ (by norm_num))
      (target d (by exact_mod_cast sz.hd) (by linarith only [hu'] : 1 ≤ u)).1
    rwa [sq_sqrt (by positivity),neg_mul,div_mul_cancel₀ _ hd.ne'] at hc
  obtain ⟨s,hs,hs'⟩ := Clock.choose sz.bits sz.hd h hg hf (by positivity)
    (le_trans h₀ (by norm_num)) ht (price N u) z
  let M := nextN N d s
  have hx : Step N M d s (6*√(u/d)) := step sz h₀ hs rfl
  obtain ⟨v,hv,hv',he,hc⟩ := propagate hx.pos hx.low hx.high hu'
  have hfail := hs' _ (step_shift hx rfl hu' hc)
  have hr := reserve hx.pos (by linarith only [hl,hu'] : 0 < log N) hx.high sz.hi hB.le
  refine ⟨M,v,hx.lt,by linarith only [hu,hv],by linarith only [hv',hl,hx.low,hu'],he,?_⟩
  change fail (price N u) z N ≤ fail (price M v) z M+2*exp (-u)+B/(d:ℝ)^3 at hfail
  linarith only [hfail,spend hv,hr]

private theorem core (h : Resample.OddPower (Density.benchmark+1)) :
    ∃ U a A : ℝ, 1 ≤ U ∧ 0<a ∧ 0<A ∧ ∀ (N z : ℕ) (u:ℝ), U ≤ u →
      fail (price N u) z N ≤ A*exp (-a*z)+4*exp (-u)+min (A/u^3) (A/log N) := by
  obtain ⟨a,K,ha,hK,hp⟩ := h
  obtain ⟨U,B,hU,hB,hstep⟩ := advance
  have hi : 0 < U := by linarith only [hU]
  have hterminal (N z : ℕ) (u : ℝ) (hl : log N ≤ 10^12*u) :
      fail (price N u) z N ≤ K*exp (-a*z) := by
    rcases (log_nat_nonneg N).eq_or_lt with h₀|h₀
    · have hf : hit (price N u) N z = hit (benchmark+1) N z := by
        funext x
        unfold hit
        simp [←h₀]
      simpa only [fail,hf] using hp z N
    exact (terminal h₀ hl z).trans (hp z N)
  have induction_bound (N z : ℕ) (u : ℝ) (hu : U ≤ u) (hl : u ≤ log N) :
      fail (price N u) z N+B/(log N)^3 ≤ K*exp (-a*z)+4*exp (-u)+B/(u^2*log N) := by
    induction N using Nat.strong_induction_on generalizing u with
    | h N ih =>
      rcases le_total (log N) (10^12*u) with h₁|h₁
      · have hh : B/(log N)^3 ≤ B/(u^2*log N) := by
          have h₂ := hi.trans_le hu
          have h₃ := h₂.trans_le hl
          apply div_le_div_of_nonneg_left hB.le (by positivity)
          rw [pow_succ (log N) 2]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₂.le hl _) h₃.le
        linarith only [hh,hterminal N z u h₁,exp_pos (-u)]
      obtain ⟨M,v,hm,hv,hv',he,hs⟩ := hstep N z u hu h₁
      have hh := ih M hm v hv hv'
      rw [he] at hh
      linarith only [hh,hs]
  refine ⟨U,a,K+B,by linarith only [hU],ha,by positivity,?_⟩
  intro N z u hu
  have ht := hi.trans_le hu
  have h₁ : K*exp (-a*z) ≤ (K+B)*exp (-a*z) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (exp_pos _).le

  have hl := log_nat_nonneg N
  rcases le_total u (log N) with h₂|h₂
  · have hn := ht.trans_le h₂
    have h₃ : B/(u^2*log N) ≤ (K+B)/u^3 := by
      rw [pow_succ u 2]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      exact mul_le_mul (le_add_of_nonneg_left hK.le)
        (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)) (by positivity) (by positivity)
    have h₄ : B/(u^2*log N) ≤ (K+B)/log N := by
      have hu' : 1 ≤ u := by linarith only [hU,hu]
      rw [←div_div]
      apply div_le_div_of_nonneg_right _ hl
      exact (div_le_self hB.le (one_le_pow₀ hu')).trans (le_add_of_nonneg_left hK.le)
    linarith only [induction_bound N z u hu h₂,h₁,le_min h₃ h₄,
      show 0 ≤ B/(log N)^3 by positivity]
  exact (hterminal N z u (by linarith only [ht,h₂])).trans (h₁.trans
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right
      (le_min (by positivity) (by positivity)))))

theorem odd (h : Resample.OddPower (Density.benchmark+1)) :
    ∃ U a A : ℝ, 1 ≤ U ∧ 0<a ∧ 0<A ∧ ∀ (N z : ℕ) (u:ℝ), U ≤ u →
      fail (price N u) z N ≤ A*exp (-a*z)+4*exp (-u)+A/u^3 := by
  obtain ⟨U,a,A,hU,ha,hA,hh⟩ := core h
  exact ⟨U,a,A,hU,ha,hA,fun N z u hu =>
    (hh N z u hu).trans (add_le_add_right (min_le_left _ _) _)⟩

theorem odd_log (h : Resample.OddPower (Density.benchmark+1)) :
    ∃ U a A : ℝ, 1 ≤ U ∧ 0<a ∧ 0<A ∧ ∀ (N z : ℕ) (u:ℝ), U ≤ u →
      fail (price N u) z N ≤ A*exp (-a*z)+4*exp (-u)+A/log N := by
  obtain ⟨U,a,A,hU,ha,hA,hh⟩ := core h
  exact ⟨U,a,A,hU,ha,hA,fun N z u hu =>
    (hh N z u hu).trans (add_le_add_right (min_le_right _ _) _)⟩

#print axioms odd
#print axioms odd_log
end Bounds.Clock
