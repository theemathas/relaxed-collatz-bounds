import Bounds.EntropyShearer
import Mathlib.Order.PiLex

/-! The lexicographically first representation of each digit sum has
the same minimality on every subset of positions. This allows an exact
Shearer bound for the cardinalities of sumsets. -/

namespace Bounds.Entropy
open Finset

variable {N M K D : ℕ} {U : Finset ℕ}

def partialSum (z : Fin N → ℤ) (I : Finset (Fin N)) (a : Fin N → ℤ) : ℤ :=
  ∑ i ∈ I, a i * z i

private def box (N D : ℕ) : Finset (Fin N → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(D : ℤ)) (D : ℤ)

private lemma mem_box {a : Fin N → ℤ} :
    a ∈ box N D ↔ ∀ i, (a i).natAbs ≤ D := by
  simp only [box, Fintype.mem_piFinset, mem_Icc]
  apply forall_congr'
  intro i
  omega

private def Canonical (D : ℕ) (z a : Fin N → ℤ) : Prop :=
  a ∈ box N D ∧ ∀ b ∈ box N D, partialSum z univ b = partialSum z univ a →
    toLex a ≤ toLex b

private lemma exists_canonical {z a : Fin N → ℤ} (ha : ∀ i, (a i).natAbs ≤ D) :
    ∃ c, Canonical D z c ∧ partialSum z univ c = partialSum z univ a := by
  let A := (box N D).filter fun b => partialSum z univ b = partialSum z univ a
  have hA : A.Nonempty := ⟨a, mem_filter.mpr ⟨mem_box.mpr ha, rfl⟩⟩
  obtain ⟨c, hc, hm⟩ := exists_min_image A toLex hA
  obtain ⟨hc, he⟩ := mem_filter.mp hc
  exact ⟨c, ⟨hc, fun b hb h => hm b (mem_filter.mpr ⟨hb, h.trans he⟩)⟩, he⟩

private lemma merge_le {z a b : Fin N → ℤ} {I : Finset (Fin N)}
    (ha : Canonical D z a) (hb : Canonical D z b)
    (hs : partialSum z I a = partialSum z I b) :
    toLex a ≤ toLex (fun i => if i ∈ I then b i else a i) := by
  apply ha.2
  · apply mem_box.mpr
    intro i
    split
    · exact mem_box.mp hb.1 i
    · exact mem_box.mp ha.1 i
  · unfold partialSum at hs ⊢
    rw [← sum_add_sum_compl I, ← sum_add_sum_compl I (fun i => a i * z i)]
    congr 1
    · exact (sum_congr rfl fun i hi => by simp [hi]).trans hs.symm
    · apply sum_congr rfl
      intro i hi
      simp [mem_compl.mp hi]

private lemma canonical_partial {z a b : Fin N → ℤ} {I : Finset (Fin N)}
    (ha : Canonical D z a) (hb : Canonical D z b)
    (hs : partialSum z I a = partialSum z I b) (i : Fin N) (hi : i ∈ I) :
    a i = b i := by
  induction i using (wellFounded_lt (α := Fin N)).induction with
  | h i ih =>
    have h₁ := Pi.apply_le_of_toLex (i := i) (merge_le ha hb hs) (by
      intro j hj
      split
      · exact ih j hj (by assumption)
      · rfl)
    have h₂ := Pi.apply_le_of_toLex (i := i) (merge_le hb ha hs.symm) (by
      intro j hj
      split
      · exact (ih j hj (by assumption)).symm
      · rfl)
    rw [if_pos hi] at h₁ h₂
    exact le_antisymm h₁ h₂

/-- Coordinates retained when translating a complete window by `j` into `U`. -/
def kept (N : ℕ) (U : Finset ℕ) (j : ℕ) : Finset (Fin N) :=
  univ.filter fun i => i.val + j ∈ U

private lemma coverage (hu : U ⊆ range M) (i : Fin N) :
    U.card - N ≤ ((range M).filter fun j => i ∈ kept N U j).card := by
  refine (show U.card - N ≤ U.card - (range i.val).card from
    by rw [card_range]; omega).trans ((le_card_sdiff _ _).trans ?_)
  apply card_le_card_of_injOn (fun u => u - i.val)
  · intro u hu'
    obtain ⟨h, h'⟩ := mem_sdiff.mp hu'
    have h₀ := mem_range.mp (hu h)
    have h₁ : i.val ≤ u := le_of_not_gt fun hlt => h' (mem_range.mpr hlt)
    change u - i.val ∈ (range M).filter fun j => i ∈ kept N U j
    simp [kept, Nat.add_sub_of_le h₁, h]
    omega
  · intro x hx y hy he
    have hx' := (mem_sdiff.mp hx).2
    have hy' := (mem_sdiff.mp hy).2
    simp only [mem_range] at hx' hy'
    change x - i.val = y - i.val at he
    omega

/-- Large complete digit sumsets force a large sumset on at least one
translate into an arbitrary sample, with loss linear in the missing fraction. -/
theorem projection {z : Fin N → ℤ} {a : Fin K → Fin N → ℤ}
    (hk : 0 < K) (ha : ∀ u i, (a u i).natAbs ≤ D)
    (hinj : Function.Injective fun u => partialSum z univ (a u))
    (hu : U ⊆ range M) (hm : 0 < M) :
    ∃ (b : Fin K → Fin N → ℤ) (j : ℕ), j < M ∧ (∀ u i, (b u i).natAbs ≤ D) ∧
      K ^ (U.card - N) ≤ (univ.image (fun u => partialSum z (kept N U j) (b u))).card ^ M := by
  choose b hb he using fun u => exists_canonical (z := z) (ha u)
  let g (j : ℕ) (u : Fin K) := partialSum z (kept N U j) (b u)
  let size j := (univ.image (g j)).card
  have hA : (univ : Finset (Fin K)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
  have hp : K ^ (U.card - N) ≤ ∏ j ∈ range M, size j := by
    have h := shearer (I := univ) (J := range M) (k := U.card - N)
      (fun i u => b u i) g hA (by
        intro x _ y _ hxy
        apply hinj
        have heq : b x = b y := funext fun i => hxy i (mem_univ _)
        exact (he x).symm.trans (by rw [heq, he])) (by
        intro i _
        refine ⟨_, filter_subset _ _, coverage hu i, ?_⟩
        intro j hj x _ y _ hs
        exact canonical_partial (hb x) (hb y) hs i (mem_filter.mp hj).2)
    simpa only [card_univ, Fintype.card_fin] using h
  obtain ⟨j, hj, hj'⟩ := exists_max_image (range M) size ⟨0, mem_range.mpr hm⟩
  refine ⟨b, j, mem_range.mp hj, fun u => mem_box.mp (hb u).1, hp.trans ?_⟩
  calc
    _ ≤ ∏ _ ∈ range M, size j := prod_le_prod (fun _ _ => Nat.zero_le _) hj'
    _ = _ := by rw [prod_const, card_range]

end Bounds.Entropy
