import Bounds.OrdinaryTest
import Bounds.DensityPolicy
import Bounds.LadderTaoWord

noncomputable section
namespace Bounds.Resample
open Finset Real Filter Tao
open scoped Classical

def scale (N : ℕ) := Nat.log 2 N / 1000
def nextN (N d s : ℕ) := 3^d * N / 2^s
def good (d : ℕ) (ε : ℝ) := (range (3*d)).filter (fun s : ℕ => |(s:ℝ) - 2*d| ≤ ε*d)
def hit (C : ℝ) (N z x : ℕ) : Prop :=
  ∃ t : ℕ, log N / 10 ≤ t ∧ (t:ℝ) ≤ C * log N ∧ Prefix.ordinary^[t] (2*x+1) ≤ 2^z
def fail (C : ℝ) (z N : ℕ) : ℝ :=
  Density.mass N (fun x => ¬ hit C N z x) / N

def Move (C : ℝ) (N d s : ℕ) : Prop :=
  ∀ t : ℕ, log (nextN N d s) / 10 ≤ t → (t:ℝ) ≤ C * log (nextN N d s) →
    log N / 10 ≤ (d:ℝ)+s+t ∧ (d:ℝ)+s+t ≤ C * log N

def StepLaw (C : ℝ) : Prop :=
  ∀ (A : ℕ) (ε : ℝ), 0 < ε →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ z : ℕ,
      (∀ s ∈ good (scale N) ε, Move C N (scale N) s) →
      ∃ s ∈ good (scale N) ε, fail C z N ≤
        fail C z (nextN N (scale N) s) + K / (scale N:ℝ)^A

end Bounds.Resample
