import Bounds.BasinMean

/-! Prefix comparison through averaging over cuts. -/
noncomputable section
namespace Bounds.BasinMean
open Density Filter

def Averaged : Prop :=
  ∀ Q : ℕ, 1 ≤ Q → ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ m : ℕ in atTop,
    ∀ i d : ℕ, d < 2^i → ∀ U V : ℝ,
      (∀ s : ℕ, s ≤ m/Q → avg s (fun x => max (gap s - inc i s d x) 0) ≤ U) →
      (∀ s : ℕ, s ≤ m/Q → loss (m-s) ≤ V) →
      gap m - avg m (inc i m d) ≤ 10000*U + H*V + 1

end Bounds.BasinMean
