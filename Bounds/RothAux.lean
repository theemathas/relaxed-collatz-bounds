import Bounds.RothInterface
import Bounds.RidoutPoint

/-! The common auxiliary-polynomial inequality at variable degrees. -/
noncomputable section
namespace Bounds.Roth
open Finset Real Ridout

def Auxiliary : Prop :=
  ∀ {n r s C : ℕ} {ε : ℝ} {K : ℕ}, 0 < ε → 10 ≤ ε^2*n → Index n ε K →
    0 < r → 0 < s → ∀ (d M : Fin n → ℕ) (L : ℝ) (p : ∀ i, Point r s C (M i)),
    (∀ i, 0 < d i) → (∀ i j, i < j → K*d j ≤ d i) →
    (∀ i, (K:ℝ)*(1+∑ j, (d j:ℝ)) ≤ d i * log (p i).x.den) →
    0 < L → (∀ i, 1 ≤ M i) → (∀ i, (2*C+1:ℝ)*(d i*M i:ℝ) ≤ L) →
    (∑ i, (d i:ℝ)*M i) ≤ 100*(1+∑ i, (d i:ℝ)) + 8*L*ε*n

end Bounds.Roth
