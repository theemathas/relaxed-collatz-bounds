import Bounds.RothBasic
import Bounds.RidoutBoxBasic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Interface between the variable degree index and the two-base problem. -/
noncomputable section
namespace Bounds.Roth
open Finset Real Ridout
variable {n : ℕ}

def value {d : Fin n → ℕ} (c : Box d → ℤ) (j : Fin n → ℕ) (x : Fin n → ℚ) : ℚ :=
  ∑ v, (c v:ℚ) * mon (fun i => (v i).val) j x

def Index (n : ℕ) (ε : ℝ) (K : ℕ) : Prop :=
  ∀ (d : Fin n → ℕ) (x : Fin n → ℚ) (c : Box d → ℤ),
    (∀ i, 0 < d i) → (∀ i j, i < j → K*d j ≤ d i) →
    (∀ i, x i ≠ 0) → (∀ i, (K:ℝ)*(1+∑ j, (d j:ℝ)) ≤ d i * log (x i).den) →
    c ≠ 0 → (∀ v, |(c v:ℝ)| ≤ exp (4*(1+∑ i, (d i:ℝ)))) →
    ∃ j, (∀ i, (j i:ℝ) ≤ ε*d i) ∧ value c j x ≠ 0

def IndexTheorem : Prop := ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, Index n ε K

end Bounds.Roth
