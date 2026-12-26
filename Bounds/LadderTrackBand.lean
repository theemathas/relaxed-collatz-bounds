import Bounds.LadderTrackCompare

/-!
# Simultaneous first-passage law

A band may be chosen using the entire trajectory. It only needs to be
nonempty with high probability, and every target in it must tend to
infinity and be subpower uniformly in probability.
-/

noncomputable section
namespace Bounds.Track
open Real Density Finset Variable Plan Filter Normal ProbabilityTheory
open scoped Classical Topology

abbrev Band := ℕ → ℕ → Set ℝ

def Allowed (Y : Band) (N x u : ℕ) (c : ℝ) :=
  (Y N x).Nonempty ∧ ∀ y ∈ Y N x, (2:ℝ)^u ≤ y ∧ log y ≤ c*log N

def Bands (Y : Band) : Prop :=
  ∀ (u : ℕ) (c r : ℝ), 0<c → 0<r → ∀ᶠ N : ℕ in atTop,
    mass N (fun i => ¬Allowed Y N (i+1) u c) ≤ N*r

def Query (Y : Band) (t : ℝ) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ N x, (Y N x).Nonempty → ((∀ y ∈ Y N x, By x y t) → P N x) ∧
    (P N x → ∃ y ∈ Y N x, By x y t)

variable {Y : Band} {P : ℕ → ℕ → Prop} {N u : ℕ} {t c r δ : ℝ}

theorem shift_mass (p : ℕ → Prop) (N : ℕ) :
    mass N (fun x => p (x+1)) ≤ mass N p+1 := by
  have h : mass N (fun x => p (x+1))+(if p 0 then (1:ℝ) else 0) =
      mass N p+(if p N then (1:ℝ) else 0) := by
    rw [mass_eq,mass_eq,←sum_range_succ, sum_range_succ']
  have h₀ : 0 ≤ (if p 0 then (1:ℝ) else 0) := by split <;>norm_num
  have h₁ : (if p N then (1:ℝ) else 0) ≤ 1 := by split <;>norm_num
  linarith only [h,h₀,h₁]

theorem thin (N : ℕ) (hr : 0<r) :
    mass N (fun i => ((i+1:ℕ):ℝ) < N*r) ≤ N*r := by
  apply le_trans (mass_mono (Q:=fun i => i<⌊N*r⌋₊) le_rfl ?_)
    ((mass_small ..).trans (Nat.floor_le (by positivity)))
  intro i _ h
  exact Nat.le_floor h.le

theorem matches_on (hq : Query Y t P)
    (hr : 0<r) (he : δ = (31+|t|)*r) (hN : 0<log N)
    (hs : 1/r ≤ r*√(log N)) (hs' : 1/r ≤ r^2/2*log N)
    (hc : c≤r^2/2)
    (h₁ : mass N (fun i => ¬Allowed Y N (i+1) u c) ≤ N*r)
    (h₂ : mass N (fun x => ¬Follows u c r N x) ≤ N*r)
    (h₃ : 1 ≤ N*r) :
    mass N (fun i => ¬Matches (P N (i+1)) (baseScore N i) t δ) ≤ N*δ := by
  let R := fun i => ¬Allowed Y N (i+1) u c
  let S := fun i => ¬Follows u c r N (i+1)
  let T := fun i => ((i+1:ℕ):ℝ)<N*r
  have hS : mass N S ≤ N*r+1 :=
    (shift_mass ..).trans (add_le_add h₂ le_rfl)
  apply le_trans (mass_mono (Q:=fun i => R i ∨ S i ∨ T i) le_rfl ?_)
  · apply (mass_or ..).trans
    apply (add_le_add h₁ ((mass_or ..).trans (add_le_add hS (thin N hr)))).trans
    rw [he]
    linarith only [h₃,show 0 ≤ N*|t| * r by positivity]
  intro i hi hbad
  by_contra h
  rw [not_or,not_or] at h
  obtain ⟨hY,hF,hT⟩ := h
  have hY' : Allowed Y N (i+1) u c := by exact of_not_not hY
  have hF' : Follows u c r N (i+1) := by exact of_not_not hF
  have hT' : N*r ≤ ((i+1:ℕ):ℝ) := le_of_not_gt hT
  have hh (y : ℝ) (hy : y ∈ Y N (i+1)) :
      Matches (By (i+1) y t) (baseScore N i) t δ := by
    obtain ⟨hl,hu⟩ := hY'.2 _ hy
    rw [he]
    exact compare hN hr hs hs' hc hF' (by omega) hi hT' hl hu _
  apply hbad
  refine ⟨fun hz => (hq _ _ hY'.1).1 (fun y hy => (hh y hy).1 hz),?_⟩
  intro hp
  obtain ⟨y,hy,h⟩ := (hq _ _ hY'.1).2 hp
  exact (hh y hy).2 h

theorem law (hy : Bands Y) (hq : Query Y t P) :
    Tendsto (fun N : ℕ => mass N (fun i => P N (i+1)) / N) atTop
      (𝓝 ((gaussianReal 0 variance).real (Set.Iic t))) := by
  apply cdf base_law
  intro δ hδ
  let r := δ/(31+|t|)
  have hr : 0<r := by unfold r;positivity
  have he : δ = (31+|t|)*r := by unfold r;field_simp
  obtain ⟨u,c,hc,h⟩ := scale hr
  let a := min c (r^2/2)
  have ha : 0<a := by unfold a;positivity
  have hl : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hn : Tendsto (fun N : ℕ => N*r) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hr
  filter_upwards [h,hy u a r ha hr,hl.eventually (eventually_gt_atTop 0),
    (root_log.const_mul_atTop hr).eventually (eventually_ge_atTop (1/r)),
    (hl.const_mul_atTop (by positivity : 0<r^2/2)).eventually (eventually_ge_atTop (1/r)),
    hn.eventually (eventually_ge_atTop 1)] with N hf hu hN hs hs' h₃
  apply matches_on hq hr he hN hs hs' (show a ≤ r^2/2 from min_le_right ..) hu _ h₃
  apply le_trans (mass_mono le_rfl ?_) hf
  intro x _ hx he'
  exact hx (fun y hy' hh => he' y hy' (hh.trans (mul_le_mul_of_nonneg_right
    (min_le_left ..) hN.le)))

#print axioms law
end Bounds.Track
