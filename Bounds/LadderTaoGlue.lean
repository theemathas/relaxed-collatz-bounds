import Bounds.LadderTaoRes
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Splitting a word at a bit position
-/

namespace Bounds.Tao
open Finset

def lift (s : ℕ) (v : Word) := v.image (fun i => s+i)
def glue (s : ℕ) (w v : Word) := w ∪ lift s v

def low (s : ℕ) (w : Word) := w.filter (fun i => i<s)
def highPart (s : ℕ) (w : Word) := (w.filter (fun i => s ≤ i)).image (fun i => i-s)

variable {s b t r : ℕ} {w v : Word}

theorem small_side (h : w ⊆ range s) (hi : i ∈ w) : i < s := mem_range.mp (h hi)

theorem left_glue (h : w ⊆ range s) (v : Word) : low s (glue s w v) = w := by
  ext i
  simp only [glue,low,lift,mem_filter,mem_union,mem_image]
  constructor
  · rintro ⟨hi|⟨k,_,rfl⟩,hl⟩
    · exact hi
    omega
  exact fun hi => ⟨.inl hi,small_side h hi⟩

theorem right_glue (h : w ⊆ range s) (v : Word) : highPart s (glue s w v) = v := by
  ext i
  simp only [glue,highPart,lift,mem_filter,mem_union,mem_image]
  constructor
  · rintro ⟨j,⟨hw|⟨k,hk,rfl⟩,hj⟩,rfl⟩
    · have := small_side h hw
      omega
    simpa using hk
  exact fun hi => ⟨s+i,⟨.inr ⟨i,hi,rfl⟩,by omega⟩,by omega⟩

theorem glue_parts (w : Word) (s : ℕ) : glue s (low s w) (highPart s w) = w := by
  ext i
  simp only [glue,highPart,low,lift,mem_filter,mem_union,mem_image]
  constructor
  · rintro (⟨hi,_⟩|⟨_,⟨j,⟨hj,h⟩,rfl⟩,rfl⟩)
    · exact hi
    rwa [Nat.add_sub_of_le h]
  intro hi
  exact (lt_or_ge i s).imp (fun h => ⟨hi,h⟩)
    (fun h => ⟨_,⟨i,⟨hi,h⟩,rfl⟩,Nat.add_sub_of_le h⟩)

theorem glue_disjoint (h : w ⊆ range s) (v : Word) :
    Disjoint w (lift s v) := by
  apply disjoint_left.mpr
  intro i hi h'
  have := small_side h hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp h'
  omega

theorem glue_subset (h : w ⊆ range s) (hv : v ⊆ range t) :
    glue s w v ⊆ range (s+t) := by
  intro i hi
  rw [mem_range]
  rcases mem_union.mp hi with hi|hi
  · have := small_side h hi; omega
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  exact Nat.add_lt_add_left (small_side hv hk) _

theorem card_lift (s : ℕ) (v : Word) : (lift s v).card = v.card :=
  card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)

theorem card_glue (h : w ⊆ range s) (v : Word) :
    (glue s w v).card = w.card+v.card := by
  rw [glue,card_union_of_disjoint (glue_disjoint h v),card_lift]

theorem low_subset (s : ℕ) (w : Word) : low s w ⊆ range s :=
  fun _ hi => mem_range.mpr (mem_filter.mp hi).2

theorem high_subset (h : w ⊆ range (s+t)) : highPart s w ⊆ range t := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have := small_side h (mem_filter.mp hj).1
  have hh := (mem_filter.mp hj).2
  exact mem_range.mpr (by omega)

theorem rank_low (h : w ⊆ range s) (v : Word) {i : ℕ} (hi : i ∈ w) :
    uprank (glue s w v) i = uprank w i+v.card := by
  have he : (glue s w v).filter (fun j => i<j) = glue s (w.filter (fun j => i<j)) v := by
    rw [glue,glue,filter_union]
    congr 1
    apply filter_true_of_mem
    intro j hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hj
    have := small_side h hi
    omega
  rw [uprank,he,card_glue ((filter_subset ..).trans h)]
  rfl

theorem rank_high (h : w ⊆ range s) (v : Word) (i : ℕ) :
    uprank (glue s w v) (s+i) = uprank v i := by
  have he : (glue s w v).filter (fun j => s+i<j) =
      lift s (v.filter (fun j => i<j)) := by
    ext j
    simp only [glue,lift,mem_filter,mem_image,mem_union]
    constructor
    · rintro ⟨hj|⟨k,hk,rfl⟩,hi⟩
      · have := small_side h hj; omega
      exact ⟨k,⟨hk,by omega⟩,rfl⟩
    rintro ⟨k,⟨hk,hki⟩,rfl⟩
    exact ⟨.inr ⟨k,hk,rfl⟩,by omega⟩
  rw [uprank,he,card_lift]
  rfl

theorem value_glue (h : w ⊆ range s) (v : Word) :
    value (glue s w v) = 3^v.card*value w + 2^s*value v := by
  unfold value
  rw [show glue s w v=w ∪ lift s v by rfl,
    sum_union (glue_disjoint h v),mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [show w ∪ lift s v = glue s w v by rfl,rank_low h v hi,pow_add]
    ring
  rw [lift,sum_image (fun _ _ _ _ e => Nat.add_left_cancel e)]
  apply sum_congr rfl
  intro i _
  change 2^(s+i) * 3^(uprank (glue s w v) (s+i)) = _
  rw [rank_high h,pow_add]
  ring

end Bounds.Tao
