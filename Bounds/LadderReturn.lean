import Bounds.RejoinGate

/-!
# A chain of gates at separated gain levels
-/

noncomputable section
namespace Bounds.Rejoin
open RelaxedCollatz Density Speed Finset

def Cross (x i n t : ℕ) (ρ : ℚ) (E : ℕ) : Prop :=
  ∃ k p y : ℕ, k ≤ n ∧ p ≤ t ∧
    ρ ≤ ratio p k ∧ ratio p k ≤ 2*ρ ∧
    value x (best i x) i ≤ ratio p k*y ∧
    ratio p k*y ≤ value x (best i x) i + ρ*E ∧
    (0<p → y%3≠0) ∧ best (n-k) y ≤ t-p ∧
    Runs x (best i x+p) (i+k) y

def Crossings : Prop :=
  ∃ C : ℕ, ∀ {n t i x m : ℕ} {w : ℕ → ℚ},
    3^t*2^(2*m) ≤ 2^n → best (i+n) x ≤ best i x+t →
    (∀ j<m, 1 ≤ w j ∧ w j ≤ 2^(2*m)) →
    (∀ j:ℕ, j+1<m → 2*w j ≤ w (j+1)) →
    ∃ E : ℕ → ℕ, (∀ j ∈ range m, Cross x i n t (w j) (E j)) ∧
      (∑ j ∈ range m, E j) ≤ C*n

end Bounds.Rejoin
