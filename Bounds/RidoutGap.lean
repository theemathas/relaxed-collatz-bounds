import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A separation condition for the two fixed bases at scale M. -/
namespace Bounds.Ridout
open Real

def Gap (r s C M : ℕ) : Prop :=
  ∀ X Y a b : ℕ, 0 < X → 0 < Y → X ≠ Y → r^a ∣ X → s^b ∣ Y →
    log X ≤ C*(M:ℝ) → log Y ≤ C*(M:ℝ) →
    (r:ℝ)^a*s^b < exp M * X * |(X:ℝ)-Y|

end Bounds.Ridout
