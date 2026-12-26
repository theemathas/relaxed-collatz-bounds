import Bounds.PrefixCompare

/-! Stretched exponential exceptional fractions on the upper half
of a dyadic interval of lifts. -/
noncomputable section
namespace Bounds.Prefix
open Real Density Trade Filter

def Small (P : ℕ → ℕ → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop,
    mass (2^M) (fun y => 2^M ≤ 2*y ∧ P M y) ≤ (2:ℝ)^M*exp (-c*√M)

variable {P Q : ℕ → ℕ → Prop} {d E : ℕ} {C r : ℝ}

theorem root_grow : Tendsto (fun M : ℕ => √(M:ℝ)) atTop atTop :=
  tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem small (h : ∃ R : ℕ, 20 ≤ R ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop,
    mass (2^M) (fun y => 2^M ≤ 2*y ∧ P M y) ≤ (2:ℝ)^M*exp (-c*window R M)) :
    Small P := by
  obtain ⟨R,hR,c,hc,h⟩ := h
  have hr : 0 < R := by omega
  refine ⟨c/√(8*R),by positivity,?_⟩
  filter_upwards [h,(window_grow hr).eventually (eventually_ge_atTop 1)] with M hm hh
  apply hm.trans
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by positivity)
  have h₁ : (M:ℝ) ≤ 8*R*(window R M:ℝ)^2 := by exact_mod_cast window_large hr hh
  have h₂ := Real.sqrt_le_sqrt h₁
  rw [sqrt_mul (by positivity), sqrt_sq (by positivity)] at h₂
  field_simp
  linarith only [h₂]

theorem Small.or (h : Small P) (k : Small Q) :
    Small (fun M y => P M y ∨ Q M y) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,k⟩ := k
  let u := min c d/2
  have hu : 0 < u := half_pos (lt_min hc hd)
  refine ⟨u,hu,?_⟩
  filter_upwards [h,k,(tendsto_exp_atTop.comp (root_grow.const_mul_atTop hu)).eventually
    (eventually_ge_atTop 2)] with M hm km he
  change 2 ≤ exp (u*√M) at he
  apply le_trans _ ((mass_or (2^M) (fun y => 2^M ≤ 2*y ∧ P M y)
    (fun y => 2^M ≤ 2*y ∧ Q M y)).trans (add_le_add hm km) |>.trans ?_)
  · exact mass_mono le_rfl fun _ _ h => and_or_left.mp h
  let F := fun x : ℝ => (2:ℝ)^M*exp (-x*√M)
  have ha (x : ℝ) (hx : 2*u ≤ x) : F x ≤ F (2*u) :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hx) (sqrt_nonneg _))) (by positivity)
  have hv : F u = F (2*u)*exp (u*√M) := by
    unfold F
    rw [mul_assoc,←exp_add]
    ring_nf
  change F c + F d ≤ F u
  rw [hv]
  have h₁ : 2*u = min c d := by unfold u; ring
  linarith only [ha c (h₁.trans_le (min_le_left ..)),ha d (h₁.trans_le (min_le_right ..)),
    mul_le_mul_of_nonneg_left he (show 0 ≤ F (2*u) by unfold F; positivity)]

theorem Small.mono (h : Small P) (k : ∀ᶠ M : ℕ in atTop, ∀ y, Q M y → P M y) :
    Small Q := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [h,k] with M hm km
  exact le_trans (mass_mono le_rfl fun y _ q => ⟨q.1,km y q.2⟩) hm

theorem low (g : Growth d E r) (hc : C < rate r) :
    Small (fast d E C) := small (lower g hc)

theorem high (hf : Feasible d 1 E) (hc : rate (2*log 2) < C) :
    Small (fun M y => ¬fast d E C M y) := by
  obtain ⟨R,hR,c,hc,h⟩ := finish hf hc
  exact small ⟨R,hR,c,hc,h.mono fun M h =>
    le_trans (mass_mono le_rfl fun _ _ q => q.2) h⟩

theorem right (hd : 0 < d) (hf : Feasible d 1 E) :
    Small (fun M y => vote d E M y ≠ true) := by
  have h := high hf (show rate (2*log 2) < base+1/400 by unfold base; linarith)
  have k := low (universal (by decide : 0<1) 0)
    (show base-1/400 < rate (2*log 2) by unfold base; linarith)
  apply (h.or k).mono
  filter_upwards [eventually_ge_atTop 200] with M hm y hn
  by_contra! hv
  exact hn (yes hd hm hv.1 hv.2)

theorem wrong (hd : 0 < d) (hf : ¬Feasible d 1 E) :
    Small (fun M y => vote d E M y = true) := by
  have h := low (blocked hd hf) gap
  have k := high (show Feasible 1 1 0 from ⟨0,0,0,.nil _,le_rfl⟩)
    (show rate (2*log 2) < base+1/400 by unfold base; linarith)
  apply (h.or k).mono
  apply Eventually.of_forall
  intro M y hn
  by_contra! hv
  exact no hd hv.1 hv.2 hn

end Bounds.Prefix
