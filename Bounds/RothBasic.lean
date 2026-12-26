import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-! Generalized binomial jets for a two-block coefficient array. -/
noncomputable section
namespace Bounds.Roth
open Finset Matrix

variable {ι U V : Type} [Fintype ι] [Fintype U] [Fintype V] {r : ℕ}

def mon (m j : ι → ℕ) (x : ι → ℚ) : ℚ :=
  ∏ i, ((Nat.choose (m i) (j i) : ℚ) * x i ^ m i)

def wr (c : U → V → ℚ) (u : U → ι → ℕ) (v : V → ℕ)
    (j : Fin r → ι → ℕ) (x : ι → ℚ) (y : ℚ) : ℚ :=
  (Matrix.of fun k l : Fin r =>
    ∑ a, ∑ b, c a b * mon (u a) (j k) x * (Nat.choose (v b) l.val : ℚ) * y ^ (v b)).det

def Splits (ι U V : Type) [Fintype ι] [Fintype U] [Fintype V] : Prop :=
  ∀ (c : U → V → ℚ) (u : U → ι → ℕ) (v : V → ℕ),
    c ≠ 0 → Function.Injective u → Function.Injective v →
    ∃ r : ℕ, 0 < r ∧ r ≤ Fintype.card V ∧ ∃ j : Fin r → ι → ℕ,
      (∀ k i, j k i < r) ∧
      (∃ x y, wr c u v j x y ≠ 0) ∧
      (∀ x y z w, wr c u v j x y * wr c u v j z w =
                  wr c u v j x w * wr c u v j z y)

end Bounds.Roth
