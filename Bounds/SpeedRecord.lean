import Bounds.DensityMean

/-! The up counts at successive first crossings of a tilted halving
threshold. Every loss of an operation in a restart is accounted for by
a change of the horizon in the definition of `best`. -/

noncomputable section
namespace Bounds.Speed
open Density

def waitUp (A : ℕ) := Nat.log 2 (72*3^A)+1

def mark (c : ℝ) (i a : ℕ) := i+⌈c*a⌉₊

structure Marks (c : ℝ) (x a m : ℕ) (f : ℕ → ℕ) : Prop where
  mono : Monotone f
  le : ∀ i, f i ≤ a
  pure : ∀ i h, i+h ≤ m → f (i+h) = f i →
    ∃ l : ℕ, l ≤ 4 ∧ 2^h ∣ (3^(f i)*x/2^(mark c i (f i)) + l)
  join : ∀ i j u, i < j → j ≤ m → 20 ≤ i → f i < f (i+1) → u+14 ≤ f i →
    let b := mark c i (f i) - waitUp (f i-u)
    ∃ z l h : ℕ, l ≤ 1000 ∧ h ≤ 1000 ∧ z+h = (3^u*x/2^b + l) ∧
      best (mark c j (f j) - b) z ≤ f j - u

end Bounds.Speed
