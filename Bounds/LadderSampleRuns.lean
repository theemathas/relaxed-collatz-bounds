import Bounds.LadderRuns
import Bounds.LadderSelect

/-!
# Run count for samples avoiding forbidden intervals

Each interior right endpoint is charged to a different column of
the sparse expansion. This works in either orientation.
-/

namespace Bounds.Ladder
open Finset

theorem sample_runs {J G n : ℕ} {j : Fin J → ℕ} {F : ℕ → ℕ} {V : Finset ℕ}
    (hF : Monotone F ∨ Antitone F) (hV : V ⊆ range n)
    (hv : ∀ i < n, i ∈ V ↔ Separated G j (F i)) :
    (ends V).card ≤ J+1 := by
  let S := (ends V).filter (fun i => i+1 < n)
  have hs : ends V ⊆ insert (n-1) S := by
    intro i hi
    have hin := mem_range.mp (hV (mem_filter.mp hi).1)
    by_cases he : i = n-1
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨hi,by omega⟩))
  have h : ∀ i : S, ∃ t : Fin J, F (i.val+1) < j t + G ∧ j t < F (i.val+1) + G := by
    intro i
    obtain ⟨hi,hn⟩ := mem_filter.mp i.property
    have hbad := mt (hv _ hn).mpr (mem_filter.mp hi).2
    unfold Separated at hbad
    push Not at hbad
    exact hbad
  choose t ht using h
  have neq (x y : S) (hxy : x.val < y.val) : t x ≠ t y := by
    intro he
    have hy := (mem_filter.mp (mem_filter.mp y.property).1).1
    have hgood := (hv _ (mem_range.mp (hV hy))).mp hy (t y)
    have hx := ht x
    have hy' := ht y
    rw [he] at hx
    rcases hF with hf|hf
    · have := hf (show x.val+1 ≤ y.val from hxy)
      have := hf (show y.val ≤ y.val+1 by omega)
      omega
    · have := hf (show x.val+1 ≤ y.val from hxy)
      have := hf (show y.val ≤ y.val+1 by omega)
      omega
  have hinj : Function.Injective t := by
    intro x y he
    rcases lt_trichotomy x.val y.val with h|h|h
    · exact False.elim (neq x y h he)
    · exact Subtype.ext h
    · exact False.elim (neq y x h he.symm)
  have hcard : S.card ≤ J := by simpa using Fintype.card_le_of_injective t hinj
  exact ((card_le_card hs).trans (card_insert_le _ _)).trans (by omega)

end Bounds.Ladder
