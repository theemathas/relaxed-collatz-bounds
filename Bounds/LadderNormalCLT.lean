import Bounds.LadderNormal

/-!
# The characteristic-function formulation of the clock CLT
-/

noncomputable section
namespace Bounds.Normal
open Real Finset Filter
open scoped Topology

def CLT (f : ℕ → ℕ) : Prop :=
  ∀ θ : ℝ, Tendsto (fun N : ℕ =>
    (∑ x ∈ range N, Complex.exp (((θ*((f x:ℝ)-Variable.rate*log N)/√(log N):ℝ):ℂ)*Complex.I)) /
      (N:ℂ)) atTop (𝓝 ((exp (-V*θ^2):ℝ):ℂ))

end Bounds.Normal
