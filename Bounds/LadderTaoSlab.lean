import Bounds.LadderTaoGlue

/-! Split off the last l applied shortcuts, keeping the number of ups
in these positions. -/

namespace Bounds.Tao
open Finset

abbrev Block := Σ _ : ℕ, Word × Word

abbrev slab (s l R : ℕ) : Finset Block :=
  (range R).sigma fun j => (range l).powersetCard j ×ˢ words s (R-j)

def sliced (s : ℕ) (w : Word) : Block :=
  ⟨(highPart s w).card,highPart s w,low s w⟩

def assembled (s : ℕ) (p : Block) : Word := glue s p.2.2 p.2.1

variable {s l R : ℕ} {p : Block} {w : Word}

theorem mem_slab : p ∈ slab s l R ↔ p.1<R ∧
    (p.2.1 ⊆ range l ∧ p.2.1.card=p.1) ∧ p.2.2 ∈ words s (R-p.1) := by
  simp only [slab,mem_sigma,mem_range,mem_product,mem_powersetCard]

theorem sliced_mem (hs : 0 < s) (hw : w ∈ words (s+l) R) :
    sliced s w ∈ slab s l R := by
  obtain ⟨hw,hc,hz⟩ := mem_words.mp hw
  have hz' : 0 ∈ low s w := mem_filter.mpr ⟨hz.resolve_left (by omega),hs⟩
  have hp := card_pos.mpr (show (low s w).Nonempty from ⟨0,hz'⟩)
  have he := card_glue (low_subset s w) (highPart s w)
  rw [glue_parts,hc] at he
  unfold sliced
  exact mem_slab.mpr ⟨show (highPart s w).card < R by omega,⟨high_subset hw,rfl⟩,
    mem_words.mpr ⟨low_subset ..,show (low s w).card=R-(highPart s w).card by omega,.inr hz'⟩⟩

theorem assembled_mem (hs : 0 < s) (hp : p ∈ slab s l R) :
    assembled s p ∈ words (s+l) R := by
  obtain ⟨hj,⟨hv,hv'⟩,hw⟩ := mem_slab.mp hp
  obtain ⟨hw,hc,hz⟩ := mem_words.mp hw
  unfold assembled
  exact mem_words.mpr ⟨glue_subset hw hv,by rw [card_glue hw];omega,
    .inr (mem_union_left _ (hz.resolve_left hs.ne'))⟩

theorem sliced_assembled (hp : p ∈ slab s l R) :
    sliced s (assembled s p) = p := by
  obtain ⟨_,⟨_,hv'⟩,hw⟩ := mem_slab.mp hp
  obtain ⟨hw,_,_⟩ := mem_words.mp hw
  unfold sliced assembled
  rw [right_glue hw,left_glue hw,hv']

theorem sum_split {G : Type} [AddCommMonoid G] (f : ℕ → G)
    (hs : 0 < s) (l R : ℕ) :
    ∑ w ∈ words (s+l) R, f (value w) =
    ∑ j ∈ range R, ∑ v ∈ (range l).powersetCard j, ∑ w ∈ words s (R-j),
      f (2^s*value v + 3^j*value w) := by
  have he : ∑ w ∈ words (s+l) R, f (value w) =
      ∑ p ∈ slab s l R, f (value (assembled s p)) := by
    refine sum_bij' (fun w _ => sliced s w) (fun p _ => assembled s p)
      (fun _ hw => sliced_mem hs hw) (fun _ hp => assembled_mem hs hp)
      (fun _ _ => glue_parts ..) (fun _ hp => sliced_assembled hp) ?_
    exact fun w _ => by unfold assembled sliced; simp only [glue_parts]
  rw [he,slab,sum_sigma]
  apply sum_congr rfl
  intro j _
  rw [sum_product]
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro w hw
  change f (value (glue s w v)) = _
  rw [value_glue (mem_words.mp hw).1,(mem_powersetCard.mp hv).2,add_comm]

end Bounds.Tao
