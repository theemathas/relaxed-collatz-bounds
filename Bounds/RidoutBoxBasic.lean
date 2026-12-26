import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Coordinate boxes for the auxiliary polynomial. -/

namespace Bounds.Ridout

abbrev Box {n : ℕ} (d : Fin n → ℕ) := ∀ i, Fin (d i+1)

end Bounds.Ridout
