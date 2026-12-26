import Bounds.DensityCount

/-! A high success count along a bounded nondecreasing sequence of choices. -/

namespace Bounds.Speed
open Finset
open scoped Classical

def Many (C R m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Monotone f ∧ (∀ i, f i ≤ C*m) ∧
    m ≤ R * ((range m).filter (fun i => P i (f i) x)).card

end Bounds.Speed
