import Bounds.LiftTest

/-! Truncating the geometric clock retains its centered first moment. -/
noncomputable section
namespace Bounds.Resample
open Filter Real Finset Tao

private theorem pascal (s d : ℕ) :
    (words (s+1) (d+1)).card = (words s (d+1)).card + (words s d).card := by
  rw [words_succ, card_union_of_disjoint (disjoint_succ s d),
    card_image_of_injOn (inj_succ s d)]

private theorem size_bias (s d : ℕ) :
    s * (words s d).card = d * (words (s+1) (d+1)).card := by
  induction s generalizing d with
  | zero => cases d <;> simp [pascal]
  | succ s ih =>
    cases d with
    | zero => simp
    | succ d =>
      rw [pascal s d,pascal (s+1) (d+1),pascal s d]
      have h := ih d
      rw [pascal] at h
      nlinarith only [h,ih (d+1)]

theorem prob_shift (d s : ℕ) : prob d s * s = 2*d*prob (d+1) (s+1) := by
  have h : (s:ℝ) * (words s d).card = d * (words (s+1) (d+1)).card := by
    exact_mod_cast size_bias s d
  unfold prob
  rw [pow_succ]
  field_simp
  linarith only [h]

private theorem shift_good {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, good (d+1) (min 1 ε/4) ⊆ (good d ε).image Nat.succ ∧
      (good d ε).image Nat.succ ⊆ good (d+1) (ε+1) := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop 8,
    (ht.const_mul_atTop hε).eventually (eventually_ge_atTop 4)] with d hd he
  have hd' : (8:ℝ) ≤ d := by exact_mod_cast hd
  constructor
  · intro s hs
    obtain ⟨_,hh⟩ := mem_filter.mp hs
    rw [Nat.cast_add,Nat.cast_one] at hh
    have h₁ : |(s:ℝ)-2*(d+1:ℝ)| ≤ 1/4*((d:ℝ)+1) :=
      hh.trans (mul_le_mul_of_nonneg_right (by gcongr; exact min_le_left _ _) (by positivity))
    have h₂ : |(s:ℝ)-2*(d+1:ℝ)| ≤ ε/4*((d:ℝ)+1) :=
      hh.trans (mul_le_mul_of_nonneg_right (by gcongr; exact min_le_right _ _) (by positivity))
    have h₃ := mul_le_mul_of_nonneg_left hd' hε.le
    cases s with
    | zero =>
      rw [Nat.cast_zero] at h₁
      linarith only [hd',(abs_le.mp h₁).1]
    | succ s =>
      refine mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_range.mpr ?_,abs_le.mpr ?_⟩,rfl⟩
      · have hu := (abs_le.mp h₁).2
        push_cast at hu
        exact_mod_cast (show (s:ℝ) < 3*d by linarith only [hd',hu])
      obtain ⟨hl,hu⟩ := abs_le.mp h₂
      push_cast at hl hu
      constructor <;> linarith only [hl,hu,h₃,he,hε]
  rintro t ht
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
  obtain ⟨hs,hh⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hs; omega),abs_le.mpr ?_⟩
  push_cast
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  constructor <;> linarith only [hl,hu,hε,hd']

theorem bias {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, |∑ s ∈ good d ε, prob d s*((s:ℝ)-2*d)| ≤ 1/(d:ℝ)^5 := by
  have hε' : 0 < min 1 ε/4 := by positivity
  filter_upwards [eventually_ge_atTop 2,shift_good hε,clock_tail 7 hε,
    (tendsto_add_atTop_nat 1).eventually (clock_tail 7 hε')] with d hd hsub hlo hhi
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith only [hd']
  let S := (good d ε).image Nat.succ
  have hS : (∑ s ∈ S, prob (d+1) s) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg hsub.2 (fun _ _ _ => prob_nn ..)).trans
      (clock_upper _ _)
  have hS' : 1-((d:ℝ)^7)⁻¹ ≤ ∑ s ∈ S, prob (d+1) s := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub.1 (fun _ _ _ => prob_nn ..))
    apply le_trans _ hhi
    rw [zpow_neg,zpow_natCast,Nat.cast_add,Nat.cast_one]
    gcongr
    linarith
  rw [zpow_neg,zpow_natCast] at hlo
  have hs : 1-((d:ℝ)^7)⁻¹ ≤ ∑ s ∈ good d ε, prob d s := hlo
  have hu : (∑ s ∈ good d ε, prob d s) ≤ 1 := clock_upper _ _
  have he : (∑ s ∈ good d ε, prob d s*((s:ℝ)-2*d)) =
      2*d*((∑ s ∈ S, prob (d+1) s)-(∑ s ∈ good d ε, prob d s)) := by
    unfold S
    rw [sum_image Nat.succ_injective.injOn,←sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sub,prob_shift,mul_sub,mul_comm (prob d s)]
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)*d)]
  have hbound : |(∑ s ∈ S, prob (d+1) s)-(∑ s ∈ good d ε, prob d s)| ≤ ((d:ℝ)^7)⁻¹ :=
    abs_le.mpr (by constructor <;> linarith only [hS',hS,hs,hu])
  apply (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ (2:ℝ)*d)).trans
  field_simp
  exact hd'

#print axioms bias
end Bounds.Resample
