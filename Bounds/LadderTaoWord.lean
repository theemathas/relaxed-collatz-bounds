import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Words between odd states

A word of b halving times and r ordinary ups is the set of positions
of those ups, numbered from zero. The starting state is odd, so the
first position is occupied. Reading down from b−1 to zero gives the
usual iid geometric encoding. The empty word has b=r=0.
-/

namespace Bounds.Tao
open Finset

abbrev Word := Finset ℕ

def words (b r : ℕ) : Finset Word :=
  ((range b).powersetCard r).filter fun w => b=0 ∨ 0 ∈ w

def uprank (w : Word) (i : ℕ) : ℕ := (w.filter (fun j => i<j)).card

def value (w : Word) : ℕ := ∑ i ∈ w, 2^i * 3^(uprank w i)

variable {w v : Word} {b r : ℕ}

theorem mem_words : w ∈ words b r ↔ w ⊆ range b ∧ w.card=r ∧ (b=0 ∨ 0 ∈ w) := by
  simp only [words,mem_filter,mem_powersetCard,and_assoc]

theorem absent (h : w ∈ words b r) : b ∉ w := by
  intro hb
  exact Nat.lt_irrefl _ (mem_range.mp ((mem_words.mp h).1 hb))

@[simp] theorem words_zero : words 0 0 = {∅} := by simp [words]

@[simp] theorem words_zero_left (r : ℕ) : words 0 (r+1) = ∅ := by
  ext w
  simp [mem_words]
  aesop

@[simp] theorem words_zero_right (b : ℕ) : words (b+1) 0 = ∅ := by
  ext w
  simp [mem_words]
  aesop

theorem words_succ (b r : ℕ) :
    words (b+1) (r+1) = words b (r+1) ∪ (words b r).image (insert b) := by
  ext w
  rw [mem_union,mem_image,mem_words]
  constructor
  · rintro ⟨hw,hr,hz⟩
    have hu (i) (hi : i ∈ w) := mem_range.mp (hw hi)
    by_cases h : b ∈ w
    · right
      refine ⟨w.erase b,mem_words.mpr ⟨?_,?_,?_⟩,insert_erase h⟩
      · intro i hi
        obtain ⟨hne,hm⟩ := mem_erase.mp hi
        exact mem_range.mpr (by have := hu i hm; omega)
      · rw [card_erase_of_mem h,hr]; omega
      rcases eq_or_ne b 0 with hb|hb
      · exact .inl hb
      exact .inr (mem_erase.mpr ⟨Ne.symm hb,hz.resolve_left (by omega)⟩)
    left
    refine mem_words.mpr ⟨?_,hr,.inr (hz.resolve_left (by omega))⟩
    intro i hi
    have hne : i ≠ b := fun e => h (e ▸ hi)
    exact mem_range.mpr (by have := hu i hi; omega)
  rintro (h|⟨v,h,rfl⟩)
  · obtain ⟨hw,hr,hz⟩ := mem_words.mp h
    refine ⟨hw.trans (range_mono (by omega)),hr,.inr ?_⟩
    rcases hz with rfl|hz
    · have := card_le_card hw
      simp [hr] at this
    exact hz
  have hb := absent h
  obtain ⟨hv,hr,hz⟩ := mem_words.mp h
  refine ⟨?_,by rw [card_insert_of_notMem hb,hr],.inr ?_⟩
  · rw [range_add_one]
    exact insert_subset_insert b hv
  exact mem_insert.mpr (by rcases hz with h|h;exact .inl h.symm;exact .inr h)

theorem disjoint_succ (b r : ℕ) :
    Disjoint (words b (r+1)) ((words b r).image (insert b)) := by
  apply disjoint_left.mpr
  intro w hw hh
  obtain ⟨v,_,rfl⟩ := mem_image.mp hh
  exact absent hw (mem_insert_self ..)

theorem inj_succ (b r : ℕ) : Set.InjOn (insert b : Word → Word) (words b r : Set Word) := by
  intro w hw v hv he
  change w ∈ words b r at hw
  change v ∈ words b r at hv
  have h := congrArg (fun t : Word => t.erase b) he
  simpa only [erase_insert (absent hw),erase_insert (absent hv)] using h

theorem value_succ (hw : w ⊆ range b) : value (insert b w) = 2^b+3*value w := by
  have hb : b ∉ w := fun h => Nat.lt_irrefl _ (mem_range.mp (hw h))
  have hz : uprank (insert b w) b = 0 := by
    unfold uprank
    rw [card_eq_zero]
    ext i
    simp
    intro hi
    rcases hi with rfl|hi
    · omega
    have := mem_range.mp (hw hi)
    omega
  rw [value,value,sum_insert hb,hz,pow_zero,mul_one,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have h : uprank (insert b w) i = uprank w i+1 := by
    unfold uprank
    rw [filter_insert,if_pos (mem_range.mp (hw hi)),
      card_insert_of_notMem (fun h => hb (mem_filter.mp h).1)]
  rw [h,pow_succ]
  ring

end Bounds.Tao
