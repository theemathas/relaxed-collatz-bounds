import Bounds.DensityExponential
import Bounds.DensityOrdinary

/-! Upper bound at every rate strictly above the variational speed. -/

noncomputable section
namespace Bounds.Density
open RelaxedCollatz Real Finset Filter
open scoped Classical

def response (p : ℝ) : ℝ := (1+p)/drift p

/-- Candidate limiting time per natural logarithm. -/
def speed : ℝ := response μ

theorem drift_half {p : ℝ} (hp : p ≤ 1/2) : 0 < drift p := by
  have h := log_pos (by norm_num : (1:ℝ)<4/3)
  rw [log_four_thirds] at h
  unfold drift
  linarith only [h,mul_le_mul_of_nonneg_right hp
    (log_nonneg (by norm_num : (1:ℝ)≤3))]

theorem speed_pos : 0 < speed :=
  div_pos (by have := μ_nonneg; positivity) (drift_half μ_half)

theorem speed_test {C : ℝ} (hc : speed < C) :
    ∃ p : ℝ, μ < p ∧ 1+p ≤ C*drift p := by
  have hh : 1+μ < C*drift μ := (div_lt_iff₀ (drift_half μ_half)).mp hc
  have hC := speed_pos.trans hc
  have h3 := log_pos (by norm_num : (1:ℝ)<3)
  have h0 : 0 < 1+C*log 3 := by positivity
  obtain ⟨d,hd,h⟩ := exists_between
    (div_pos (sub_pos.mpr hh) h0)
  have h' := (lt_div_iff₀ h0).mp h
  refine ⟨μ+d,by linarith,?_⟩
  unfold drift at h' ⊢
  linarith only [h']

theorem mean_block {p C : ℝ} {h : ℕ} (hc : 0 < C)
    (hp : 1+p ≤ C*drift p) (hh : C*log 2 ≤ h)
    (x : ℕ) (good : ¬ Over p h x) : Block false C (2^h) x := by
  obtain ⟨y,q⟩ := best_run h x
  obtain ⟨e,f⟩ := trace_of_runs q
  exact block_of_trace f (by simp) (not_lt.mp good) le_rfl
    (lt_of_le_of_lt (best_bound h x) Nat.lt_two_pow_self) hc hp hh

theorem mean_twoPart {K : ℕ}
    (fin : ∀ x, 2 ≤ x → Within x 1 (K * (Nat.log 2 x)^2))
    {ν C : ℝ} (hv : 0 < ν) (hc : speed < C) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ N : ℕ in atTop,
    mass N (fun x => 0 < x ∧ ¬ TwoPart false C (K*⌈ν*rad 2 N⌉₊^2) x) ≤
      N*exp (-d*rad 2 N) := by
  obtain ⟨p,hp,hc'⟩ := speed_test hc
  obtain ⟨c,hc₀,h⟩ := over_bound hp
  have hC := speed_pos.trans hc
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have hr : 0 < c*ν/2 := by positivity
  have hu := rad_tendsto (by decide : 0 < 2)
  have ht := hu.const_mul_atTop hv
  have ht' : Tendsto (fun N => ⌈ν*rad 2 N⌉₊) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [ht.eventually (eventually_ge_atTop (b:ℝ))] with N hN
    exact Nat.cast_le (α:=ℝ) |>.mp (hN.trans (Nat.le_ceil _))
  refine ⟨c*ν/2,hr,?_⟩
  filter_upwards [ht'.eventually h,ht.eventually (eventually_ge_atTop (C*log 2)),
    absorb_transfer (by decide : 0<2) hC.le hr,
    hu.eventually (poly_exp 2 hC (mul_pos hv h2))] with N hN hmin ha hb
  let m := ⌈ν*rad 2 N⌉₊
  have hm : ν*rad 2 N ≤ m := Nat.le_ceil _
  have hb' : ⌊C*log N⌋₊ ≤ 2^m := by
    rw [rad_pow (by decide)] at hb
    apply Nat.floor_le_of_le
    apply hb.trans
    push_cast
    have hg : exp (m*log 2) = (2:ℝ)^m := by rw [exp_nat_mul,exp_log (by norm_num)]
    rw [← hg,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hm h2.le]
  apply (mass_twoPart hC.le (mean_block hC hc' (hmin.trans hm))
    (quadratic_finish fin m) (by positivity) hb' (exp_pos (-c*m)).le
    (fun M => by simpa using hN M)).trans
  exact ha _ _ hC.le le_rfl (by linarith only [mul_le_mul_of_nonneg_left hm hc₀.le])

private theorem suffix_budget {K : ℕ} {L C ν : ℝ} (hc : C < L)
    (hv : 0 < ν) (hq : 8*K*ν^2 ≤ L-C) {N x : ℕ}
    (hn : 1 ≤ ν*rad 2 N) (hx : log N ≤ 2*log x) :
    (↑(K*⌈ν*rad 2 N⌉₊^2):ℝ) ≤ (L-C)*log x := by
  have h' : (⌈ν*rad 2 N⌉₊:ℝ) ≤ 2*(ν*rad 2 N) := by
    linarith only [hn,Nat.ceil_lt_add_one (mul_nonneg hv.le (rad_nonneg 2 N))]
  push_cast
  calc
    _ ≤ K*(2*(ν*rad 2 N))^2 := by gcongr
    _ = 4*K*ν^2*log N := by rw [← rad_pow (by decide : 0<2) N]; ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hq (log_nat_nonneg N),
        mul_le_mul_of_nonneg_left hx (sub_pos.mpr hc).le]

/-- Upper deviations for the true optimal time at every fixed
tolerance, with exp(-c sqrt(log N)) exceptional fraction. -/
theorem upper_of_speed {L : ℝ} (hl : speed < L) :
    Rare 2 (fun x => L*log x < tau x) := by
  obtain ⟨C,hC,hL⟩ := exists_between hl
  obtain ⟨K,hK⟩ := quadratic_within
  have hk : 0 < 8*((K:ℝ)+1) := by positivity
  obtain ⟨ν,hv,hv'⟩ := exists_between
    (lt_min zero_lt_one (div_pos (sub_pos.mpr hL) hk))
  have h1 := hv'.trans_le (min_le_left _ _)
  have h2 := (lt_div_iff₀ hk).mp (hv'.trans_le (min_le_right _ _))
  have hq : 8*K*ν^2 ≤ L-C := by
    apply le_trans _ h2.le
    linarith only [mul_le_mul_of_nonneg_left h1.le
      (show 0 ≤ K*ν by positivity),hv]
  obtain ⟨d,hd,h⟩ := mean_twoPart hK hv hC
  apply rare_of_large (by decide) hd
  filter_upwards [h, ((rad_tendsto (by decide : 0<2)).const_mul_atTop hv).eventually
    (eventually_ge_atTop 1)] with N hN hn
  apply le_trans _ hN
  apply mass_mono le_rfl
  intro x _ hx
  have hp : 0 < x := by
    by_contra! hz
    have ht := hx.2
    simp [show x = 0 by omega,tau] at ht
  refine ⟨hp,fun p => ?_⟩
  linarith only [hx.2,p.cost hp,suffix_budget hL hv hq hn hx.1]

theorem upper_speed {ε : ℝ} (he : 0 < ε) :
    Rare 2 (fun x => (speed+ε)*log x < tau x) :=
  upper_of_speed (by linarith)

end Bounds.Density
