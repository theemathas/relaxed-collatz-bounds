import Bounds.RothBasic
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A lowest-weight basis selected directly from the given vectors,
including coordinates in which each pivot starts a new column. -/

noncomputable section
namespace Bounds.Roth
open Finset Module Submodule

variable {U E : Type} [AddCommGroup E] [Module ℚ E]

structure Pivot (f : U → E) (w : U → ℕ) (r : ℕ) where
  pick : Fin r → U
  inj : Function.Injective pick
  independent : LinearIndependent ℚ (fun i => f (pick i))
  coeff : U → Fin r → ℚ
  expand : ∀ a, ∑ i, coeff a i • f (pick i) = f a
  first : ∀ i, coeff (pick i) i = 1
  low : ∀ a i, coeff a i ≠ 0 → w (pick i) ≤ w a

private def fresh (f : U → E) (w : U → ℕ) (a : U) : Prop :=
  f a ∉ span ℚ (f '' {b | w b < w a})

private theorem pivot_indep {f : U → E} {w : U → ℕ} (hw : Function.Injective w)
    {r : ℕ} (p : Fin r → U) (hp : Function.Injective p) (hh : ∀ i, fresh f w (p i)) :
    LinearIndependent ℚ (fun i => f (p i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra h
  obtain ⟨k,hk,hmax⟩ := exists_max_image (univ.filter (fun j => g j ≠ 0))
    (fun j => w (p j)) ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hk' := (mem_filter.mp hk).2
  let V := span ℚ (f '' {a | w a < w (p k)})
  have hv : ∑ j ∈ univ.erase k, g j • f (p j) ∈ V := by
    apply V.sum_mem
    intro j hj
    by_cases hz : g j = 0
    · simp [hz]
    apply V.smul_mem
    refine subset_span (Set.mem_image_of_mem f ?_)
    exact lt_of_le_of_ne (hmax j (mem_filter.mpr ⟨mem_univ _,hz⟩))
      (fun he => (mem_erase.mp hj).1 (hp (hw he)))
  rw [←sum_erase_add _ _ (mem_univ k),add_eq_zero_iff_eq_neg] at hg
  rw [hg] at hv
  have hq := V.smul_mem (g k)⁻¹ (V.neg_mem hv)
  rw [neg_neg,inv_smul_smul₀ hk'] at hq
  exact hh k hq

private theorem pivot_span {f : U → E} {w : U → ℕ} {r : ℕ}
    {p : Fin r → U} (hp : ∀ a, fresh f w a → ∃ i, p i = a)
    (a : U) :
    f a ∈ span ℚ ((fun i => f (p i)) '' {i | w (p i) ≤ w a}) := by
  by_cases hx : fresh f w a
  · obtain ⟨i,rfl⟩ := hp a hx
    exact subset_span ⟨i,show w (p i) ≤ w (p i) from le_rfl,rfl⟩
  unfold fresh at hx
  refine (mem_span.mp (not_not.mp hx)) _ ?_
  rintro _ ⟨b,hb,rfl⟩
  have hb' : w b < w a := hb
  exact span_mono (Set.image_mono (fun _ hi => le_trans hi hb'.le)) (pivot_span hp b)
termination_by w a

private theorem pivot_coeff {f : U → E} {w : U → ℕ} {r : ℕ}
    {p : Fin r → U} (hp : ∀ a, fresh f w a → ∃ i, p i = a)
    (a : U) : ∃ c : Fin r → ℚ,
      (∑ i, c i • f (p i) = f a) ∧ ∀ i, c i ≠ 0 → w (p i) ≤ w a := by
  let b (i : Fin r) := if w (p i) ≤ w a then f (p i) else 0
  have hb : f a ∈ span ℚ (Set.range b) := by
    refine span_mono ?_ (pivot_span hp a)
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,if_pos hi⟩
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℚ).mp hb
  refine ⟨fun i => if w (p i) ≤ w a then c i else 0, ?_, ?_⟩
  · refine (sum_congr rfl ?_).trans hc
    intro i _
    by_cases h : w (p i) ≤ w a <;> simp [b,h]
  · intro i h
    exact of_not_not (fun h' => h (if_neg h'))

theorem pivot [Fintype U] (f : U → E) {w : U → ℕ} (hw : Function.Injective w) :
    ∃ r : ℕ, Nonempty (Pivot f w r) := by
  classical
  let e := (Fintype.equivFin {a : U // fresh f w a}).symm
  let p := fun i => (e i).val
  have hp : Function.Injective p := Subtype.val_injective.comp e.injective
  have ht (a) (h : fresh f w a) : ∃ i, p i = a := by
    refine ⟨e.symm ⟨a,h⟩,?_⟩
    simp [p]
  have hi := pivot_indep (f:=f) hw p hp (fun i => (e i).property)
  choose c hc hl using pivot_coeff ht
  refine ⟨_,⟨⟨p,hp,hi,c,hc,?_,hl⟩⟩⟩
  intro i
  have h := (Fintype.linearIndependent_iffₛ.mp hi (c (p i))
    (fun j => if i=j then 1 else 0) (by
      rw [hc]
      simp [ite_smul]) i)
  simpa using h

theorem Pivot.rank {f : U → E} {w : U → ℕ} {r : ℕ} (p : Pivot f w r) :
    finrank ℚ (span ℚ (Set.range f)) = r := by
  let g := fun i => f (p.pick i)
  have he : span ℚ (Set.range f) = span ℚ (Set.range g) := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨a,rfl⟩
      rw [←p.expand a]
      exact sum_mem (fun i _ => smul_mem _ _ (subset_span (Set.mem_range_self i)))
    · apply span_mono
      rintro _ ⟨i,rfl⟩
      exact Set.mem_range_self _
  rw [he,finrank_span_eq_card p.independent,Fintype.card_fin]

theorem pivot_rank [Fintype U] (f : U → E) {w : U → ℕ} (hw : Function.Injective w)
    {r : ℕ} (h : finrank ℚ (span ℚ (Set.range f)) = r) : Nonempty (Pivot f w r) := by
  obtain ⟨s,⟨p⟩⟩ := pivot f hw
  rw [←h,p.rank]
  exact ⟨p⟩

end Bounds.Roth
