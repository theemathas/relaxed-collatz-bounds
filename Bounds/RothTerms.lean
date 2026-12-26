import Bounds.RothRead
import Bounds.RothInterface

/-! Monomial terms for a normalized Wronskian with the last variable
split off. Each column chooses one monomial of the original polynomial. -/
noncomputable section
namespace Bounds.Roth
open Finset Ridout Real
open scoped Classical

variable {n r : ℕ} {d : Fin (n+1) → ℕ}

abbrev Term (d : Fin (n+1) → ℕ) (r : ℕ) := Equiv.Perm (Fin r) × (Fin r → Box d)

def order (j : Fin r → Fin n → ℕ) (σ : Equiv.Perm (Fin r)) (k : Fin r) :
    Fin (n+1) → ℕ := Fin.snoc (j (σ k)) k.val

def coeff (c : Box d → ℤ) (j : Fin r → Fin n → ℕ) (t : Term d r) : ℤ :=
  (Equiv.Perm.sign t.1 : ℤ) * ∏ k, (c (t.2 k) *
    ∏ i, (Nat.choose (t.2 k i).val (order j t.1 k i):ℤ))

def first (t : Term d r) (i : Fin n) := ∑ k, (t.2 k i.castSucc).val

def last (t : Term d r) := ∑ k, (t.2 k (Fin.last n)).val

def Expansion : Prop :=
  ∀ {n : ℕ} {d : Fin (n+1) → ℕ} (c : Box d → ℤ) {H : ℝ},
    c ≠ 0 → (∀ v, |(c v:ℝ)| ≤ exp H) →
    ∃ r : ℕ, 0 < r ∧ r ≤ d (Fin.last n)+1 ∧ ∃ j : Fin r → Fin n → ℕ,
    (∀ k i, j k i < r) ∧ separated (coeff c j) first last ∧
    (∑ t, |(coeff c j t:ℝ)|) ≤ exp (r * (H+4*(1+∑ i, (d i:ℝ))))

end Bounds.Roth
