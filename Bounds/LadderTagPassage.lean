import Bounds.LadderTagGaussian
import Bounds.LadderTrackGaussian

/-!
# The same limiting law inside arbitrary invariant sets

The factorization is uniform over all invariant predicates, including
unions of forward coalescence classes selected separately at each N.
-/

noncomputable section
namespace Bounds.Track
open Real Density Finset Variable Plan Filter Normal ProbabilityTheory
open scoped Classical Topology

variable {Y : Band} {P : ℕ → ℕ → Prop} {t : ℝ}

def test (t : ℝ) (N i : ℕ) := Tag.Event N t 0 (score 1 (i+1))

def Consistent (P : ℕ → ℕ → Prop) (t : ℝ) :=
  ∀ δ : ℝ, 0<δ → ∀ᶠ N : ℕ in atTop,
    mass N (fun i => ¬Matches (P N (i+1)) (baseScore N i) t δ) ≤ N*δ

theorem consistent (hy : Bands Y) (hq : Query Y t P) : Consistent P t := by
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

theorem union_law (h : Consistent P t) :
    Tendsto (fun N : ℕ => mass N (fun i => P N (i+1) ∨ test t N i) / N) atTop
      (𝓝 (Tag.Phi t)) := by
  apply cdf (t:=t) base_law
  intro δ hδ
  filter_upwards [h δ hδ,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_gt_atTop 0)] with N hn hN
  change 0 < log N at hN
  have hm (i : ℕ) : test t N i ↔ baseScore N i ≤ t := by
    rw [test,Tag.Event,add_zero,baseScore,normalized,div_le_iff₀ (Real.sqrt_pos.mpr hN)]
    constructor <;> intro h₀ <;> linarith only [h₀]
  apply le_trans (mass_mono (Q:=fun i =>
    ¬Matches (P N (i+1)) (baseScore N i) t δ) le_rfl ?_)
  · exact hn
  intro i _ hbad hgood
  apply hbad
  exact ⟨fun h => .inl (hgood.1 h), fun h =>
    h.elim hgood.2 (fun h' => ((hm i).mp h').trans (le_add_of_nonneg_right hδ.le))⟩

theorem dominate (N : ℕ) (A P Q : ℕ → Prop) :
    mass N (fun i => A i ∧ P i) / N + mass N Q / N ≤
      mass N (fun i => A i ∧ Q i) / N + mass N (fun i => P i ∨ Q i) / N := by
  rw [←add_div,←add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [mass_eq,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : A i <;> by_cases p : P i <;> by_cases q : Q i <;> norm_num [h,p,q]

theorem independent_of_consistent (hc : Consistent P t) {η : ℝ} (he : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ A, Basin.Stable A →
      |mass N (fun i => A (i+1) ∧ P N (i+1)) / N - Basin.density A*Tag.Phi t| ≤ η := by
  let δ := η/3
  have hd : 0<δ := by unfold δ;positivity
  filter_upwards [Tag.independent t hd,
    (union_law hc).eventually (gt_mem_nhds (lt_add_of_pos_right (Tag.Phi t) hd)),
    (cdf (P:=fun N i => P N (i+1)) base_law hc).eventually (lt_mem_nhds (sub_lt_self (Tag.Phi t) hd)),
    (Tag.limit_shift t 0).eventually (lt_mem_nhds (sub_lt_self (Tag.Phi t) hd))]
    with N ht hu hl hb A hA
  let U i := P N (i+1)
  let V i := test t N i
  let B i := A (i+1)
  have h₁ := dominate N B U V
  have h₂ := dominate N B V U
  rw [show (fun i => V i ∨ U i)=(fun i => U i ∨ V i) from
    funext (fun _ => propext or_comm)] at h₂
  have h₃ := ht A hA
  change |mass N (fun i => B i ∧ V i) / N - Basin.density A*Tag.Phi t| ≤ δ at h₃
  change mass N (fun i => U i ∨ V i) / N < Tag.Phi t + δ at hu
  change Tag.Phi t - δ < mass N U / N at hl
  change Tag.Phi t - δ < mass N V / N at hb
  change |mass N (fun i => B i ∧ U i) / N - Basin.density A*Tag.Phi t| ≤ η
  apply abs_le.mpr
  have he' : η=3*δ := by unfold δ;ring
  constructor <;> linarith only [he',h₁,h₂,hu,hl,hb,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

theorem independence (hy : Bands Y) (hq : Query Y t P) {η : ℝ} (he : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ A, Basin.Stable A →
      |mass N (fun i => A (i+1) ∧ P N (i+1)) / N - Basin.density A*Tag.Phi t| ≤ η :=
  independent_of_consistent (consistent hy hq) he

theorem within (hc : Consistent P t) {A : ℕ → Prop} (ha : Basin.Stable A) :
    Tendsto (fun N : ℕ => mass N (fun i => A (i+1) ∧ P N (i+1)) / N) atTop
      (𝓝 (Basin.density A*Tag.Phi t)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  filter_upwards [independent_of_consistent hc (half_pos hd)] with N h
  rw [Real.dist_eq]
  exact (h A ha).trans_lt (half_lt_self hd)

#print axioms independence
end Bounds.Track
