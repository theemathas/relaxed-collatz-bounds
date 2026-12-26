import Bounds.PriceMean

/-! A finite policy through b halvings is specified on every input
but completely determined by its values on b-bit residues. Rates in
this development are per natural logarithmic gain. -/

noncomputable section
namespace Bounds.Budget
open Density Real

structure Policy (b : ℕ) where
  a : ℕ → ℕ
  e : ℕ → ℕ
  y : ℕ → ℕ
  path : ∀ x, Trace x (a x) b (y x) (e x)
  lift_a : ∀ x j, a (x+2^b*j) = a x
  lift_e : ∀ x j, e (x+2^b*j) = e x
  lift_y : ∀ x j, y (x+2^b*j) = y x+3^(a x)*j

namespace Policy
variable {b : ℕ}

def ups (P : Policy b) : ℝ := avg b (fun x => P.a x)
def exc (P : Policy b) : ℝ := avg b (fun x => P.e x)
def gain (P : Policy b) : ℝ := b*log 2-P.ups*log 3
def length (P : Policy b) : ℝ := P.ups + b

end Policy

def Feasible (C ρ : ℝ) : Prop :=
  ∃ b : ℕ, ∃ P : Policy b, 0 < b ∧ P.length < C*P.gain ∧ P.exc < ρ*P.gain

def Fits (C ρ : ℝ) (x : ℕ) : Prop :=
  ∃ a b e, Trace x a b 1 e ∧ (a:ℝ)+b ≤ C*log x ∧ (e:ℝ) ≤ ρ*log x

end Bounds.Budget
