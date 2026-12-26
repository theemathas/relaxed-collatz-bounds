import Bounds.AggregateRate
import Bounds.LadderSingleCurve

/-! Orders of the high-price and small-positive-budget density speed gaps. -/

noncomputable section
namespace Bounds.Budget
open Real

/-- The price gap has order 1/r, the gap for fixed positive budgets
has order √ρ as the budget decreases to zero. The value of the
dual function at zero carries no feasibility assertion. -/
theorem orders :
    ∃ K : ℝ, 0 < K ∧
      (∀ r : ℝ, 0 ≤ r → (1/16)/(1+r) ≤ 3/log (4/3)-Price.speed r ∧
        3/log (4/3)-Price.speed r ≤ K/(1+r)) ∧
      (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1/10000 → 4*√ρ ≤ 3/log (4/3)-curve ρ ∧
        3/log (4/3)-curve ρ ≤ 2*√K*√ρ) :=
  Single.orders Aggregate.gain

end Bounds.Budget
