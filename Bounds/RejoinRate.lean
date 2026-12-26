import Bounds.RejoinAverage
import Bounds.BasinAveragedRate

/-! A polynomial rate of convergence for the mean minimum up
count per halving. All implicit constants are absolute. -/
noncomputable section
namespace Bounds.Rejoin
open Density BasinMean

theorem bias :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ i d : ℕ, d < 2^i →
      |avg n (inc i n d)| ≤ K*(n:ℝ)^(1-δ) :=
  rates averaged

theorem rate :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      μ*n ≤ mean n ∧ mean n ≤ μ*n + K*(n:ℝ)^(1-δ) := by
  obtain ⟨δ,K,hδ,hK,h⟩ := rate_of_averaged averaged
  exact ⟨δ,K,hδ,hK,fun n hn => ⟨μ_mean n,h n hn⟩⟩

#print axioms bias
#print axioms rate
end Bounds.Rejoin
