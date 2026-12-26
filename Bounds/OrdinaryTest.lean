import Bounds.PrefixBallot

/-! Specialize the finite majority test to the usual deterministic
Collatz map and its single-operation convention. -/
namespace Bounds.Prefix
open Density Trade Filter

def ordinary (x : ℕ) := if x%2 = 0 then x/2 else 3*x+1

variable {d x y a b e : ℕ}

theorem iterate (q : Trace x a b y e) (he : e = 0) : ordinary^[a+b] x = y := by
  induction q with
  | nil => rfl
  | @up x a b y e q ih =>
    have hn : x%2 ≠ 0 := by split at he <;> omega
    rw [Nat.succ_add,Function.iterate_succ_apply]
    have h : ordinary x = 3*x+1 := if_neg hn
    rw [h]
    exact ih (by omega)
  | @down x a b y e q ih =>
    rw [Nat.add_succ,Function.iterate_succ_apply]
    have h : ordinary (2*x) = x := by simp [ordinary]
    rw [h]
    exact ih he

theorem ordinary_path (x n : ℕ) : Feasible x (ordinary^[n] x) 0 := by
  induction n generalizing x with
  | zero => exact ⟨_,_,_,Trace.nil _,le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨a,b,e,p,he⟩ := ih (ordinary x)
    by_cases hx : x%2 = 0
    · rw [show ordinary x = x/2 from if_pos hx] at p ⊢
      have h := p.down
      rw [show 2*(x/2)=x by omega] at h
      exact ⟨_,_,_,h,he⟩
    · rw [show ordinary x = 3*x+1 from if_neg hx] at p ⊢
      exact ⟨_,_,_,p.up,by split <;> omega⟩

theorem ordinary_iff : Feasible x 1 0 ↔ ∃ n, ordinary^[n] x = 1 := by
  constructor
  · rintro ⟨a,b,e,q,he⟩
    exact ⟨a+b,iterate q (by omega)⟩
  rintro ⟨n,h⟩
  exact h ▸ ordinary_path x n

theorem individual (hd : 0 < d) :
    ∀ᶠ M : ℕ in atTop, ballot d 0 M = true ↔ ∃ n, ordinary^[n] d = 1 :=
  (recover hd).mono (fun _ h => (h 0).trans ordinary_iff)

theorem collatz_iff :
    (∀ d : ℕ, 0 < d → ∃ n, ordinary^[n] d = 1) ↔
    ∀ d : ℕ, 0 < d → ∃ᶠ M : ℕ in atTop, ballot d 0 M = true := by
  constructor
  · intro h d hd
    exact ((individual hd).mono fun _ hm => hm.mpr (h d hd)).frequently
  intro h d hd
  obtain ⟨_,h₁,h₂⟩ := ((h d hd).and_eventually (individual hd)).exists
  exact h₂.mp h₁

#print axioms recover
#print axioms simultaneous
#print axioms collatz_iff

end Bounds.Prefix
