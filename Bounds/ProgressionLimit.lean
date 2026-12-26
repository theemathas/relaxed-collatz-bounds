import Bounds.ProgressionWorst
import Bounds.RidoutBands

/-! Worst-case lower bounds from the two-base separation theorem.
All logarithms in the coefficients are natural. The exceptional
fraction on the progressions is exponentially small in the number
M of free binary digits along an unbounded sequence of scales. -/

noncomputable section
namespace Bounds.Progression
open Density Real Filter

variable {θ C r : ℝ}

theorem weighted_many (hr : 0 ≤ r) (ht : 0 < θ) (ht' : θ < 1)
    (hc : 0 < C) (h : C < Price.speed r+θ*(1/log 2+1/log 3)) :
    ∃ d : ℝ, 0 < d ∧ ∃ᶠ M : ℕ in atTop,
      let B := ⌈θ/(1-θ)*M⌉₊
      mass (2^M) (fun y => Price.Fast r C (2^B*(y+1)-1)) ≤
        (2:ℝ)^M*exp (-d*M) :=
  many Ridout.separate_often hr ht ht' hc h

theorem tau_many (ht : 0 < θ) (ht' : θ < 1)
    (hc : 0 < C) (h : C < Density.speed+θ*(1/log 2+1/log 3)) :
    ∃ d : ℝ, 0 < d ∧ ∃ᶠ M : ℕ in atTop,
      let B := ⌈θ/(1-θ)*M⌉₊
      mass (2^M) (fun y => (tau (2^B*(y+1)-1):ℝ) < C*log ((2^B*(y+1)-1:ℕ):ℝ)) ≤
        (2:ℝ)^M*exp (-d*M) :=
  slow Ridout.separate_often ht ht' hc h

theorem weighted_worst (hr : 0 ≤ r) (h : C < Price.speed r+(1/log 2+1/log 3)) :
    ∃ᶠ n : ℕ in atTop, ∀ a b e : ℕ, Trace n a b 1 e →
      C*log n < (a:ℝ)+b+r*e :=
  weighted Ridout.separate_often hr h

theorem tau_worst (h : C < Density.speed+(1/log 2+1/log 3)) :
    ∃ᶠ n : ℕ in atTop, C*log n < tau n :=
  worst Ridout.separate_often h

theorem strict_numeric : 6.7779 < Density.speed+(1/log 2+1/log 3) := by
  have h₁ : 1.44269 < 1/log 2 := (lt_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
    (by linarith only [log_two_lt_d9])
  have h₂ : 0.91023 < 1/log 3 := (lt_div_iff₀ (log_pos (by norm_num : (1:ℝ)<3))).mpr
    (by linarith only [Drift.log_three_upper])
  linarith only [h₁,h₂,SpeedCanonical.lower_speed]

theorem tau_worst_explicit : ∃ᶠ n : ℕ in atTop, 6.7779*log n < tau n :=
  tau_worst strict_numeric

end Bounds.Progression
