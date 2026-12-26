import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.IntegralCharFun

/-! Lévy continuity in one dimension, for a prescribed limiting law.
Tightness follows from the short-interval characteristic-function estimate.
Every weak cluster point then has the prescribed Fourier transform. -/
noncomputable section
namespace Bounds.Levy
open Filter Set MeasureTheory
open scoped Topology ENNReal

variable {μ : ProbabilityMeasure ℝ} {ν : ℕ → ProbabilityMeasure ℝ}

private theorem local_tail (hc : ContinuousAt (charFun (μ:Measure ℝ)) 0)
    (h : ∀ t : ℝ, Tendsto (fun i => charFun (ν i : Measure ℝ) t) atTop
      (𝓝 (charFun (μ:Measure ℝ) t))) {ε : ℝ} (he : 0<ε) :
    ∃ K : Set ℝ, IsCompact K ∧ ∀ᶠ n : ℕ in atTop, (ν n : Measure ℝ).real Kᶜ ≤ ε := by
  obtain ⟨δ,hδ,hu⟩ := Metric.continuousAt_iff.mp hc (ε/4) (by positivity)
  let r := 4/δ
  have hr : 0<r := by unfold r; positivity
  let a := -2*r⁻¹
  let b := 2*r⁻¹
  have ha : a = -(δ/2) := by unfold a r; field_simp; ring
  have hb : b = δ/2 := by unfold b r; field_simp; norm_num
  have hab : a≤b := by linarith only [ha,hb,hδ]
  have hint : ‖∫ t in a..b, 1-charFun (μ:Measure ℝ) t‖ ≤ ε/4*δ := by
    have hd : |b-a| = δ := by rw [abs_of_nonneg (by linarith)];linarith
    conv_rhs => rw [←hd]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hab] at ht
    have ht' : dist t 0 < δ := by
      rw [Real.dist_eq,sub_zero,abs_lt]
      exact ⟨by linarith only [ht.1,ha,hδ],by linarith only [ht.2,hb,hδ]⟩
    have h' := (hu ht').le
    simpa only [charFun_zero,probReal_univ,Complex.ofReal_one,dist_eq_norm,norm_sub_rev] using h'
  have hh : Tendsto
      (fun i => ∫ t in a..b, 1-charFun (ν i : Measure ℝ) t) atTop
      (𝓝 (∫ t in a..b, 1-charFun (μ:Measure ℝ) t)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F:=fun i t => 1-charFun (ν i : Measure ℝ) t) (bound:=fun _ => 2)
    · exact Eventually.of_forall fun i =>
        (stronglyMeasurable_const.sub stronglyMeasurable_charFun).aestronglyMeasurable
    · exact Eventually.of_forall fun i => Eventually.of_forall fun t _ => norm_one_sub_charFun_le_two
    · exact intervalIntegrable_const
    exact Eventually.of_forall fun t _ => tendsto_const_nhds.sub (h t)
  have hlim : 2⁻¹*r*‖∫ t in a..b, 1-charFun (μ:Measure ℝ) t‖ < ε := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ (2:ℝ)⁻¹*r))
    unfold r
    field_simp
    linarith
  refine ⟨Icc (-r) r,isCompact_Icc,?_⟩
  filter_upwards [(hh.norm.const_mul (2⁻¹*r)).eventually (gt_mem_nhds hlim)] with n hn
  have heq : (Icc (-r) r)ᶜ = {x | r < |x|} := by
    ext x
    simp only [mem_compl_iff,mem_Icc,mem_setOf_eq,←abs_le,not_le]
  rw [heq]
  exact (measureReal_abs_gt_le_integral_charFun hr).trans hn.le

private theorem initial (ν : ℕ → ProbabilityMeasure ℝ) {ε : ℝ≥0∞} (he : 0<ε) (N : ℕ) :
    ∃ K : Set ℝ, IsCompact K ∧ ∀ n<N, (ν n : Measure ℝ) Kᶜ ≤ ε := by
  induction N with
  | zero => exact ⟨∅,isCompact_empty,by simp⟩
  | succ N ih =>
    obtain ⟨K,hK,hk⟩ := ih
    obtain ⟨L,hL,hl⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ:=(ν N : Measure ℝ))) ε he
    refine ⟨K∪L,hK.union hL,fun n hn => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hu|rfl
    · exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans (hk _ hu)
    exact (measure_mono (compl_subset_compl.mpr subset_union_right)).trans (hl _ rfl)

private theorem compact (hc : ContinuousAt (charFun (μ:Measure ℝ)) 0)
    (h : ∀ t : ℝ, Tendsto (fun i => charFun (ν i : Measure ℝ) t) atTop
      (𝓝 (charFun (μ:Measure ℝ) t))) : IsCompact (closure (Set.range ν)) := by
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε he
  by_cases he' : ε=⊤
  · exact ⟨∅,isCompact_empty,by simp [he']⟩
  obtain ⟨K,hK,hk⟩ := local_tail hc h (ENNReal.toReal_pos he.ne' he')
  obtain ⟨N,hN⟩ := eventually_atTop.1 hk
  obtain ⟨L,hL,hl⟩ := initial ν he N
  refine ⟨K∪L,hK.union hL,?_⟩
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  rcases le_or_gt N n with hn|hn
  · apply le_trans (measure_mono (compl_subset_compl.mpr (subset_union_left (s:=K) (t:=L))))
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) he').mp (hN n hn)
  exact (measure_mono (compl_subset_compl.mpr subset_union_right)).trans (hl _ hn)

theorem weak (hc : ContinuousAt (charFun (μ:Measure ℝ)) 0)
    (h : ∀ t : ℝ, Tendsto (fun i => charFun (ν i : Measure ℝ) t) atTop
      (𝓝 (charFun (μ:Measure ℝ) t))) : Tendsto ν atTop (𝓝 μ) := by
  apply (compact hc h).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall (fun i => subset_closure (Set.mem_range_self i)))
  intro η _ hp
  apply Subtype.ext
  change (η:Measure ℝ)=(μ:Measure ℝ)
  apply Measure.ext_of_charFun
  funext t
  let F : ProbabilityMeasure ℝ → ℂ := fun π => charFun (π:Measure ℝ) t
  have ht : Tendsto F (𝓝 η) (𝓝 (F η)) := by
    have hu := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
      (show Tendsto id (𝓝 η) (𝓝 η) from tendsto_id) (BoundedContinuousFunction.innerProbChar t)
    simpa only [F,id_eq,charFun_eq_integral_innerProbChar] using hu
  have hm : Tendsto F (Filter.map ν atTop) (𝓝 (charFun (μ:Measure ℝ) t)) :=
    tendsto_map'_iff.mpr (h t)
  letI : (𝓝 η ⊓ Filter.map ν atTop).NeBot := hp
  exact tendsto_nhds_unique (ht.mono_left inf_le_left) (hm.mono_left inf_le_right)

#print axioms weak
end Bounds.Levy
