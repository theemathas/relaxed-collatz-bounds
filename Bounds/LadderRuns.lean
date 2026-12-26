import Bounds.LadderHarmonic
import Mathlib.Data.Nat.ModEq

/-!
# Counting separated samples

If a finite set of integers consists of M runs, the number of
samples with spacing p in any interval is at most the number of
points of the set in the interval divided by p, plus M.
-/

namespace Bounds.Ladder
open Finset

/-- Right endpoints of the nonempty runs in U. -/
def ends (U : Finset ℕ) : Finset ℕ := U.filter (fun i => i+1 ∉ U)

theorem has_end {U : Finset ℕ} {x y : ℕ} (hx : x ∈ U) (hy : y ∉ U) (hxy : x ≤ y) :
    ∃ i ∈ ends U, x ≤ i ∧ i < y := by
  induction y, hxy using Nat.le_induction with
  | base => exact False.elim (hy hx)
  | succ y h ih =>
    by_cases hy' : y ∈ U
    · exact ⟨y, mem_filter.mpr ⟨hy',hy⟩, h, Nat.lt_succ_self _⟩
    · obtain ⟨i,hi,hi',hi''⟩ := ih hy'
      exact ⟨i,hi,hi',by omega⟩

private theorem block_disjoint {A : Finset ℕ} {p : ℕ}
    (hc : ∀ x ∈ A, ∀ y ∈ A, x ≡ y [MOD p]) :
    (↑A : Set ℕ).PairwiseDisjoint (fun x => Ico x (x+p)) := by
  intro x hx y hy hxy
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hz
  obtain ⟨h₃,h₄⟩ := mem_Ico.mp hz'
  exact hxy (le_antisymm ((hc x hx y hy).le_of_lt_add (h₁.trans_lt h₄))
    ((hc y hy x hx).le_of_lt_add (h₃.trans_lt h₂)))

theorem blocks_in {A I : Finset ℕ} {p : ℕ}
    (hc : ∀ x ∈ A, ∀ y ∈ A, x ≡ y [MOD p])
    (hI : ∀ x ∈ A, Ico x (x+p) ⊆ I) :
    p*A.card ≤ I.card := by
  have h : A.biUnion (fun x => Ico x (x+p)) ⊆ I := by
    intro t ht
    obtain ⟨x,hx,hxt⟩ := mem_biUnion.mp ht
    exact hI x hx hxt
  have := card_le_card h
  rw [card_biUnion (block_disjoint hc)] at this
  simpa [Nat.card_Ico, Nat.mul_comm] using this

theorem blocks_runs {U A I : Finset ℕ} {p : ℕ}
    (hc : ∀ x ∈ A, ∀ y ∈ A, x ≡ y [MOD p]) (hA : A ⊆ U)
    (hI : ∀ x ∈ A, Ico x (x+p) ⊆ I) :
    p*A.card ≤ (U ∩ I).card + p*(ends U).card := by
  let P := fun x => Ico x (x+p) ⊆ U
  have h₁ : p*(A.filter P).card ≤ (U ∩ I).card := by
    apply blocks_in (fun x hx y hy =>
      hc x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    intro x hx t ht
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨hx' ht, hI x hx ht⟩
  have h₂ : (A.filter (fun x => ¬P x)).card ≤ (ends U).card := by
    have h : ∀ x, ∃ i, x ∈ A.filter (fun x => ¬P x) →
        i ∈ ends U ∧ i ∈ Ico x (x+p) := by
      intro x
      by_cases hx : x ∈ A.filter (fun x => ¬P x)
      · obtain ⟨hx,hx'⟩ := mem_filter.mp hx
        obtain ⟨y,hy,hy'⟩ := not_subset.mp hx'
        obtain ⟨hy₁,hy₂⟩ := mem_Ico.mp hy
        obtain ⟨i,hi,hi₁,hi₂⟩ := has_end (hA hx) hy' hy₁
        exact ⟨i,fun _ => ⟨hi,mem_Ico.mpr ⟨hi₁,hi₂.trans hy₂⟩⟩⟩
      · exact ⟨0, fun h => False.elim (hx h)⟩
    choose f hf using h
    apply card_le_card_of_injOn f (fun x hx => (hf x hx).1)
    intro x hx y hy hxy
    by_contra hne
    have hd := block_disjoint hc (mem_filter.mp hx).1 (mem_filter.mp hy).1 hne
    exact disjoint_left.mp hd (hf x hx).2 (hxy.symm ▸ (hf y hy).2)
  rw [← card_filter_add_card_filter_not (s:=A) P, mul_add]
  exact Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)

/-- Population of residue class a modulo p in U. -/
def res (U : Finset ℕ) (p a : ℕ) : ℕ := (U.filter (fun x => x % p = a)).card

theorem res_interval {U : Finset ℕ} {n : ℕ} (hU : U ⊆ range n) (p a : ℕ) :
    p*res U p a ≤ n+p := by
  rw [← card_range (n+p)]
  refine blocks_in ?_ ?_
  · intro x hx y hy
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  · intro x hx t ht
    have := mem_range.mp (hU (mem_filter.mp hx).1)
    exact mem_range.mpr ((mem_Ico.mp ht).2.trans_le (by omega))

theorem res_runs (U : Finset ℕ) (p a : ℕ) :
    p*res U p a ≤ U.card + p*(ends U).card := by
  let I := U.biUnion (fun x => Ico x (x+p))
  refine le_trans ?_ (Nat.add_le_add_right (card_le_card (inter_subset_left (s₁:=U) (s₂:=I))) _)
  refine blocks_runs ?_ (filter_subset _ _) ?_
  · intro x hx y hy
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  · intro x hx t ht
    exact mem_biUnion.mpr ⟨x,(mem_filter.mp hx).1,ht⟩

/-- Excess over the contribution already covered by the factorial. -/
def excess (U : Finset ℕ) (p i : ℕ) : ℕ := res U p (i%p) - 1 - U.card/p

theorem excess_runs (U : Finset ℕ) {p : ℕ} (hp : 0 < p) (i : ℕ) :
    excess U p i ≤ (ends U).card := by
  have h : res U p (i%p) ≤ U.card/p + (ends U).card := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_left p h
    have h₂ := Nat.lt_mul_div_succ U.card hp
    have h₃ := res_runs U p (i%p)
    rw [Nat.mul_succ, mul_add] at h₁
    rw [Nat.mul_succ] at h₂
    omega
  unfold excess
  omega

end Bounds.Ladder
