import Bounds.DensityPolicy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Quantitative exceptional sets. A bound in the half-open interval
[0,N) also implies a density limit on [1,N]. -/

noncomputable section
namespace Bounds.Density
open RelaxedCollatz Real Finset Filter
open scoped Classical Topology

theorem log_nat_nonneg (N : ℕ) : 0 ≤ log (N:ℝ) := by
  by_cases h : N = 0
  · simp [h]
  exact log_nonneg (by exact_mod_cast show 1 ≤ N by omega)

/-- k-th root of the natural logarithm. -/
def rad (k N : ℕ) : ℝ := (log (N:ℝ)) ^ ((k:ℝ)⁻¹)

theorem rad_nonneg (k N : ℕ) : 0 ≤ rad k N :=
  rpow_nonneg (log_nat_nonneg N) _

theorem rad_pow {k : ℕ} (hk : 0 < k) (N : ℕ) : (rad k N)^k = log N := by
  rw [rad, ← rpow_mul_natCast (log_nat_nonneg N), inv_mul_cancel₀ (by positivity), rpow_one]

theorem rad_tendsto {k : ℕ} (hk : 0 < k) : Tendsto (rad k) atTop atTop :=
  (tendsto_rpow_atTop (by positivity : (0:ℝ)<(k:ℝ)⁻¹)).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem rad_compare {k x N : ℕ} (hk : 0 < k) (h : log N ≤ 2*log x) :
    rad k N ≤ 2*rad k x := by
  apply le_of_pow_le_pow_left₀ hk.ne' (by have := rad_nonneg k x; positivity)
  rw [mul_pow,rad_pow hk,rad_pow hk]
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (log_nat_nonneg x)
  simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk

/-- Absorb any fixed polynomial in an exponential with positive exponent. -/
theorem poly_exp (m : ℕ) {C d : ℝ} (hc : 0 < C) (hd : 0 < d) :
    ∀ᶠ t : ℝ in atTop, C*t^m ≤ exp (d*t) := by
  have h := (isLittleO_pow_exp_atTop (n := m)).bound (by positivity : 0 < d^m/C)
  filter_upwards [eventually_ge_atTop 0,
      (tendsto_id.const_mul_atTop hd).eventually h] with t ht h'
  change ‖(d*t)^m‖ ≤ d^m/C*‖exp (d*t)‖ at h'
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),mul_pow] at h'
  field_simp at h'
  rw [mul_comm]
  exact h'

/-- Stretched exponential tail in the logarithm. -/
def Rare (k : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    mass N P ≤ N*exp (-c*rad k N)

def ZeroDensity (P : ℕ → Prop) : Prop :=
  Tendsto (fun N : ℕ => (↑((Icc 1 N).filter P).card:ℝ)/N) atTop (𝓝 0)

theorem Rare.zero {k : ℕ} {P : ℕ → Prop} (h : Rare k P) (hk : 0 < k) :
    ZeroDensity P := by
  obtain ⟨c,hc,hr⟩ := h
  have ht : Tendsto (fun N : ℕ => 2*exp (-c*rad k (N+1))) atTop (𝓝 0) := by
    have h' := tendsto_exp_neg_atTop_nhds_zero.comp
      (((rad_tendsto hk).comp (tendsto_add_atTop_nat 1)).const_mul_atTop hc)
    simpa [Function.comp_def,neg_mul] using h'.const_mul 2
  refine squeeze_zero' (.of_forall (fun N => by positivity)) ?_ ht
  filter_upwards [eventually_ge_atTop 1, (tendsto_add_atTop_nat 1).eventually hr] with N hn hN
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hlt : (0:ℝ) < N := by linarith
  have hcard : (↑((Icc 1 N).filter P).card:ℝ) ≤ mass (N+1) P := by
    unfold mass
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    simp only [mem_filter,mem_Icc,mem_range] at hx ⊢
    exact ⟨Nat.lt_succ_of_le hx.1.2,hx.2⟩
  apply (div_le_iff₀ hlt).mpr
  apply (hcard.trans hN).trans
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hN' (exp_pos (-c*rad k (N+1))).le]

theorem mass_early (N : ℕ) :
    mass N (fun x => 2*log x < log N) ≤ 2*exp (log N/2) := by
  let M := ⌈exp (log N/2)⌉₊
  have hM : (M:ℝ) < exp (log N/2) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  have he : 1 ≤ exp (log N/2) := one_le_exp (by have := log_nat_nonneg N; positivity)
  apply (mass_mono (Q := fun x => x < M) le_rfl ?_).trans
  · apply (mass_small N M).trans
    linarith
  intro x _ hx
  apply Nat.lt_ceil.mpr
  by_cases e : x = 0
  · simp [e,exp_pos]
  apply (log_lt_iff_lt_exp (by positivity : (0:ℝ)<x)).mp
  linarith

theorem rad_le_log {k N : ℕ} (hk : 0 < k) (h : 1 ≤ rad k N) :
    rad k N ≤ log N := by
  rw [← rad_pow hk N]
  simpa using pow_le_pow_right₀ h hk

/-- For a stretched exponential exceptional set it suffices to count
starts with at least half the logarithmic size of the upper endpoint. -/
theorem rare_of_large {k : ℕ} {P : ℕ → Prop} {d : ℝ}
    (hk : 0 < k) (hd : 0 < d)
    (h : ∀ᶠ N : ℕ in atTop, mass N (fun x => log N ≤ 2*log x ∧ P x) ≤
      N*exp (-d*rad k N)) : Rare k P := by
  let c := min (d/2) (1/4)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hcd : c ≤ d/2 := min_le_left _ _
  have hc4 : c ≤ 1/4 := min_le_right _ _
  refine ⟨c,hc,?_⟩
  have ht := (rad_tendsto hk).const_mul_atTop hc
  filter_upwards [h, eventually_ge_atTop 1,
    (rad_tendsto hk).eventually (eventually_ge_atTop 1),
    (tendsto_exp_atTop.comp ht).eventually (eventually_ge_atTop 3)] with N hN hn hu h3
  let u := rad k N
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hu' : 0 ≤ u := rad_nonneg _ _
  have hsmall : 2*exp (log N/2) ≤ 2*(N*exp (-(2*c)*u)) := by
    have h' : log N/2 ≤ log N + -(2*c)*u := by
      linarith only [rad_le_log hk hu,mul_le_mul_of_nonneg_right hc4 hu']
    have he := exp_le_exp.mpr h'
    rw [exp_add,exp_log hN'] at he
    exact mul_le_mul_of_nonneg_left he (by norm_num)
  have hlarge : N*exp (-d*rad k N) ≤ N*exp (-(2*c)*u) := by
    apply mul_le_mul_of_nonneg_left _ hN'.le
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hu')
  let Q := fun x : ℕ => log N ≤ 2*log x ∧ P x
  apply (mass_mono (Q := fun x => 2*log x < log N ∨ Q x) le_rfl
    (fun x _ hx => (lt_or_ge (2*log x) (log N)).imp id (fun h' => ⟨h',hx⟩))).trans
  apply (mass_or _ _ _).trans
  apply (add_le_add ((mass_early N).trans hsmall) (hN.trans hlarge)).trans
  change 3 ≤ exp (c*u) at h3
  have e : -(2*c)*u + c*u = -c*u := by ring
  rw [← e,exp_add]
  linarith only [mul_le_mul_of_nonneg_left h3
    (mul_nonneg hN'.le (exp_pos (-(2*c)*u)).le)]

theorem Rare.mono {k : ℕ} {P Q : ℕ → Prop} (h : Rare k P)
    (hp : ∀ x, Q x → P x) : Rare k Q := by
  obtain ⟨c,hc,hr⟩ := h
  exact ⟨c,hc,hr.mono fun _ hn =>
    (mass_mono le_rfl fun x _ hx => hp x hx).trans hn⟩

theorem Rare.mono_eventually {k : ℕ} {P Q : ℕ → Prop} (h : Rare k P)
    (hk : 0 < k) (hp : ∀ᶠ x : ℕ in atTop, Q x → P x) : Rare k Q := by
  obtain ⟨c,hc,hr⟩ := h
  obtain ⟨M,hm⟩ := eventually_atTop.mp hp
  apply rare_of_large hk hc
  filter_upwards [hr,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop (2*log (M:ℝ)))] with N hN hn
  apply le_trans _ hN
  apply mass_mono le_rfl
  intro x _ hx
  apply hm x _ hx.2
  by_contra! hlt
  have hl : log (x:ℝ) ≤ log M := by
    by_cases e : x = 0
    · rw [e,Nat.cast_zero,log_zero]
      exact log_nat_nonneg M
    exact log_le_log (by positivity) (Nat.cast_le.mpr hlt.le)
  change 2*log M < log N at hn
  linarith only [hl,hn,hx.1]

theorem Rare.or {k : ℕ} {P Q : ℕ → Prop} (h : Rare k P) (g : Rare k Q)
    (hk : 0 < k) : Rare k (fun x => P x ∨ Q x) := by
  obtain ⟨c,hc,hr⟩ := h
  obtain ⟨d,hd,hs⟩ := g
  let r := min c d / 2
  have h1 : 2*r ≤ c := by have : min c d ≤ c := min_le_left _ _; unfold r; linarith
  have h2 : 2*r ≤ d := by have : min c d ≤ d := min_le_right _ _; unfold r; linarith
  have h0 : 0 < r := by unfold r; positivity
  refine ⟨r,h0,?_⟩
  filter_upwards [hr,hs, (tendsto_exp_atTop.comp
    ((rad_tendsto hk).const_mul_atTop h0)).eventually (eventually_ge_atTop 2)] with N hN gN h2'
  let u := rad k N
  have hu : 0 ≤ u := rad_nonneg _ _
  have hn : 0 ≤ (N:ℝ) := by positivity
  have f (a : ℝ) (ha : 2*r ≤ a) : N*exp (-a*u) ≤ N*exp (-(2*r)*u) :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg ha) hu)) hn
  apply (mass_or N P Q).trans
  apply (add_le_add (hN.trans (f c h1)) (gN.trans (f d h2))).trans
  change 2 ≤ exp (r*u) at h2'
  rw [← show -(2*r)*u + r*u = -r*u by ring,exp_add]
  linarith only [mul_le_mul_of_nonneg_left h2' (mul_nonneg hn (exp_pos (-(2*r)*u)).le)]

end Bounds.Density
