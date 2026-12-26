import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Dist

/-! The separation condition used by the progression residue estimate. -/

namespace Bounds.Progression

def Separate (M R : ℕ) : Prop :=
  ∀ a b p q : ℕ, a ≤ R → b ≤ R → M/2 ≤ b → 0 < p → 0 < q → q ≤ 2^(M/10) →
    2^b < Nat.dist (q*3^a) (p*2^b)*2^(M/4)

end Bounds.Progression
