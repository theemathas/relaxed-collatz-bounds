import Bounds.RothBasic
import Mathlib.Tactic.Linarith

/-! A positive integral specialization separating finitely many monomials. -/

namespace Bounds.Roth
open Finset

variable {ι U : Type} [Fintype ι] [Fintype U]

def weight (w m : ι → ℕ) := ∑ i, w i * m i

private theorem assign (u : U → ι → ℕ) (s : Finset ι) :
    ∃ w : ι → ℕ, ∀ a b, weight w (u a) = weight w (u b) → ∀ i ∈ s, u a i = u b i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨w,hw⟩ := ih
    let B := univ.sup (fun a => weight w (u a)) + 1
    let y := fun i => w i + if i=j then B else 0
    have he (a) : weight y (u a) = weight w (u a) + B*u a j := by
      simp [weight,y,add_mul,sum_add_distrib,ite_mul]
    have hb (a) : weight w (u a) < B :=
      Nat.lt_succ_of_le (le_sup (f:=fun a => weight w (u a)) (mem_univ a))
    have hlt (a b) (h : u a j < u b j) :
        weight y (u a) < weight y (u b) := by
      rw [he,he]
      nlinarith only [hb a,Nat.mul_le_mul_left B (Nat.succ_le_of_lt h),
        Nat.zero_le (weight w (u b))]
    refine ⟨y, ?_⟩
    intro a b h i hi
    have h' : u a j = u b j :=
      le_antisymm (le_of_not_gt (fun h' => (hlt b a h').ne h.symm))
        (le_of_not_gt (fun h' => (hlt a b h').ne h))
    rcases mem_insert.mp hi with hji|hi
    · exact hji.symm ▸ h'
    rw [he,he,h'] at h
    exact hw a b (Nat.add_right_cancel h) i hi

theorem weights {u : U → ι → ℕ} (hu : Function.Injective u) :
    ∃ w : ι → ℕ, Function.Injective (fun a => weight w (u a)) := by
  obtain ⟨w,hw⟩ := assign u univ
  exact ⟨w,fun _ _ h => hu (funext fun i => hw _ _ h i (mem_univ i))⟩

end Bounds.Roth
