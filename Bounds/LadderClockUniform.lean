import Bounds.LadderClockWindow
import Bounds.PowerLaw

/-!
# Uniform control from the odd initial interval
-/

noncomputable section
namespace Bounds.Ride
open Real Density Resample Finset Filter Clock Variable
open scoped Classical

theorem advance :
    ∃ U B : ℝ, 10^7 ≤ U ∧ 0 < B ∧ ∀ (N z : ℕ) (u : ℝ),
      U ≤ u → 10^12*u ≤ log N →
      ∃ (M : ℕ) (v : ℝ), M < N ∧ U ≤ v ∧ v ≤ log M ∧ v^2*log M = u^2*log N ∧
        bad N z u + B/(log N)^3 + 12*exp (-v) ≤
        bad M z v + B/(log M)^3 + 12*exp (-u) := by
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
  obtain ⟨s,hs,hs'⟩ := Ride.choose sz (by linarith only [hu'] : 1≤u) h hg hf (by positivity)
    (le_trans h₀ (by norm_num)) ht z
  let M := nextN N d s
  have hx : Step N M d s (6*√(u/d)) := step sz h₀ hs rfl
  obtain ⟨v,hv,hv',he,hc⟩ := propagate hx.pos hx.low hx.high hu'
  have hfail := hs' _ (balance hx hu' hc)
  have hr := reserve hx.pos (by linarith only [hl,hu'] : 0 < log N) hx.high sz.hi hB.le
  refine ⟨M,v,hx.lt,by linarith only [hu,hv],by linarith only [hv',hl,hx.low,hu'],he,?_⟩
  change bad N z u ≤ bad M z v+3*exp (-u)+2*exp (-u)+B/(d:ℝ)^3 at hfail
  linarith only [hfail,spend hv,hr,exp_pos (-u)]

theorem growth (x i : ℕ) :
    log (Prefix.ordinary^[i] x) ≤ log x+3*i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    let y := Prefix.ordinary^[i] x
    have ht : Prefix.ordinary y ≤ 4*y := by
      unfold Prefix.ordinary
      split <;> omega
    rcases Nat.eq_zero_or_pos (Prefix.ordinary y) with h|h
    · change log (Prefix.ordinary y) ≤ _
      rw [h,Nat.cast_zero,log_zero]
      exact add_nonneg (log_nat_nonneg _) (by positivity)
    have hp : 0 < y := by omega
    have hh := log_le_log (Nat.cast_pos.mpr h) (Nat.cast_le (α:=ℝ) |>.mpr ht)
    push_cast at hh ⊢
    rw [log_mul (by positivity) (by positivity)] at hh
    change log y ≤ _ at ih
    change log (Prefix.ordinary y) ≤ _
    linarith only [hh,ih,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

theorem late {N z : ℕ} {u : ℝ} (hl : log N ≤ 10^12*u) :
    bad N z u ≤ fail (benchmark+1) z N := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mass_mono le_rfl
  intro x hx hp ht
  obtain ⟨t,h₁,h₂,h₃⟩ := ht
  apply hp
  rcases eq_or_ne N 1 with he|he
  · subst N
    have hx' : x=0 := by omega
    refine ⟨0,by simp,?_,fun j hj => ?_⟩
    · simp only [hx',Nat.mul_zero,Nat.zero_add,Function.iterate_zero_apply]
      exact one_le_pow₀ (by decide)
    simp [Nat.eq_zero_of_le_zero hj,hx']
  have hn : 2 ≤ N := by omega
  have hh : 1/2 ≤ log N := log2_bounds.1.trans
    (log_le_log (by norm_num) (by exact_mod_cast hn))
  have hL : 0 < log N := by linarith only [hh]
  have hu : 0 < u := by linarith only [hL,hl]
  have hv : log N ≤ 10^6*√(u*log N) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hl hL.le]
  have ht' : log (2*x+1:ℕ) ≤ 3*log N := by
    have hh' := log_le_log (by positivity)
      ((Nat.cast_le (α:=ℝ)).mpr (show 2*x+1 ≤ 2*N by omega))
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by positivity) (by positivity)] at hh'
    linarith only [hh',hh,log2_bounds.2]
  change (t:ℝ) ≤ (rate+1)*log N at h₂
  refine ⟨t,by simpa using h₁,h₃,?_⟩
  intro j hj
  have hj' : (j:ℝ) ≤ 31*log N := by
    linarith only [(Nat.cast_le (α:=ℝ)).mpr hj,h₂,mul_le_mul_of_nonneg_right rate_le hL.le]
  have hg : log (Prefix.ordinary^[j] (2*x+1)) ≤ 100*log N := by
    linarith only [growth (2*x+1) j,hj',ht',hL]
  rw [Nat.cast_zero,zero_add,paid hL]
  linarith only [mul_le_mul_of_nonneg_left hg rate_pos.le,hj',hv,
    mul_le_mul_of_nonneg_right rate_le hL.le,hL]

theorem odd_bad :
    ∃ U a A : ℝ, 1 ≤ U ∧ 0<a ∧ 0<A ∧ ∀ (N z : ℕ) (u:ℝ), U ≤ u →
      bad N z u ≤ A*exp (-a*z)+12*exp (-u)+A/log N := by
  obtain ⟨a,K,ha,hK,hp⟩ := Resample.power (C:=benchmark+1) (by linarith)
  obtain ⟨U,B,hU,hB,hstep⟩ := advance
  have hi : 0 < U := by linarith only [hU]
  have hterminal (N z : ℕ) (u : ℝ) (hl : log N ≤ 10^12*u) :
      bad N z u ≤ K*exp (-a*z) := by
    exact (late hl).trans (hp z N)
  have induction_bound (N z : ℕ) (u : ℝ) (hu : U ≤ u) (hl : u ≤ log N) :
      bad N z u+B/(log N)^3 ≤ K*exp (-a*z)+12*exp (-u)+B/(u^2*log N) := by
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
    have h₄ : B/(u^2*log N) ≤ (K+B)/log N := by
      have hu' : 1 ≤ u := by linarith only [hU,hu]
      rw [←div_div]
      apply div_le_div_of_nonneg_right _ hl
      exact (div_le_self hB.le (one_le_pow₀ hu')).trans (le_add_of_nonneg_left hK.le)
    linarith only [induction_bound N z u hu h₂,h₁,h₄,
      show 0 ≤ B/(log N)^3 by positivity]
  exact (hterminal N z u (by linarith only [ht,h₂])).trans (h₁.trans
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right
      (by positivity))))

#print axioms odd_bad
end Bounds.Ride
