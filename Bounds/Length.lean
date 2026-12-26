import Bounds.Iteration

/-! Exact path length using one edge of Step per operation. -/

namespace Bounds
open RelaxedCollatz

def Steps : ℕ → ℕ → ℕ → Prop
  | 0, x, y => x = y
  | k+1, x, y => ∃ z, Step x z ∧ Steps k z y

theorem runs_steps {x a b y : ℕ} (p : Runs x a b y) (hx : 0 < x) :
    Steps (a+b) x y := by
  induction p with
  | nil => rfl
  | up _ ih =>
    rw [Nat.succ_add]
    exact ⟨_,⟨hx,.inl rfl⟩,ih (by omega)⟩
  | down _ ih => exact ⟨_,⟨hx,.inr ⟨by omega,by omega⟩⟩,ih (by omega)⟩

theorem steps_runs {n x y : ℕ} (h : Steps n x y) :
    ∃ a b, Runs x a b y ∧ a+b = n := by
  induction n generalizing x with
  | zero =>
    have e : x = y := h
    subst y
    exact ⟨0,0,.nil _,rfl⟩
  | succ n ih =>
    obtain ⟨z,⟨_,hs⟩,hp⟩ := h
    obtain ⟨a,b,p,he⟩ := ih hp
    rcases hs with rfl | ⟨hx,rfl⟩
    · exact ⟨a+1,b,.up p,by omega⟩
    · have pd := Runs.down p
      rw [show 2*(x/2) = x by omega] at pd
      exact ⟨a,b+1,pd,by omega⟩

theorem exact_length {n x y : ℕ} (hx : 0 < x) :
    Steps n x y ↔ ∃ a b, Runs x a b y ∧ a+b = n := by
  refine ⟨steps_runs,?_⟩
  rintro ⟨a,b,p,rfl⟩
  exact runs_steps p hx

theorem has_length (x : ℕ) (hx : 0 < x) : ∃ n, Steps n x 1 := by
  obtain ⟨_,a,b,p,_⟩ := reach_within (relaxed_collatz x hx)
  exact ⟨a+b,runs_steps p hx⟩

open scoped Classical

/-- The minimum total number of operations for x > 0. Extended by 0 at 0. -/
noncomputable def tau (x : ℕ) : ℕ :=
  if hx : 0 < x then Nat.find (has_length x hx) else 0

theorem tau_attained {x : ℕ} (hx : 0 < x) : Steps (tau x) x 1 := by
  rw [tau,dif_pos hx]
  exact Nat.find_spec (has_length x hx)

theorem tau_le {x n : ℕ} (hx : 0 < x) (h : Steps n x 1) : tau x ≤ n := by
  rw [tau,dif_pos hx]
  exact Nat.find_min' (has_length x hx) h

end Bounds
