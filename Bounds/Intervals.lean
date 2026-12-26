import Bounds.RothIndex
import Bounds.EntropyProgression
import Bounds.ProgressionCaps

/-! A large set of inputs in each sufficiently long interval is slow
for every exception budget simultaneously. -/
noncomputable section
namespace Bounds.Progression
open Real Finset Filter Density
open scoped Classical

variable {δ ε : ℝ}

theorem intervals (hδ : 0 < δ) (hδ' : δ < 1) (he : δ*extra < ε) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ H : ℕ, (N:ℝ)^(1-σ) ≤ H → H ≤ N →
        (N:ℝ)^δ ≤ (((Ico N (N+H)).filter (fun x =>
          ∀ a b e, Trace x a b 1 e →
            (Budget.curve (e/log x) + extra - ε)*log x ≤ (a:ℝ)+b)).card:ℝ) :=
  frontier_intervals Roth.separate hδ hδ' he

theorem dyadic (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
      (N:ℝ)^δ ≤ (((Ico N (2*N)).filter (fun x =>
        ∀ a b e, Trace x a b 1 e →
          (Budget.curve (e/log x) + extra - ε)*log x ≤ (a:ℝ)+b)).card:ℝ) :=
  frontier_dyadic Roth.separate he

#print axioms intervals
#print axioms dyadic

end Bounds.Progression
