import Bounds.Descent
import Bounds.Length
import Bounds.Loops
import Bounds.LocalVerified
import Bounds.ReplaceVerified
import Bounds.Exponential
import Bounds.Lower
import Bounds.Safety
import Bounds.Additive
import Bounds.Backward

/-! Quantitative relaxed Collatz bounds. The finite local, loop and
replacement certificates have been checked in the corresponding modules. -/

namespace Bounds
open RelaxedCollatz

/-- An explicit logarithmic-cost fixed-factor descent at all large inputs. -/
theorem descent (x : ℕ) (hx : 50000 ≤ x) :
    ∃ y a b : ℕ, Runs x a b y ∧
      a+b ≤ 11000000000 * Nat.log 2 x ∧ 2001*y ≤ 2000*x := by
  obtain ⟨y,⟨a,b,p,h⟩,hy⟩ := descent_of_rules localRule loopRule replaceRule x hx
  exact ⟨y,a,b,p,h,hy⟩

/-- A worst-case bound on the total number of U and D operations. -/
theorem quadratic :
    ∃ C : ℕ, ∀ x : ℕ, 2 ≤ x →
      ∃ a b : ℕ, Runs x a b 1 ∧ a+b ≤ C * (Nat.log 2 x)^2 :=
  quadratic_of_rules localRule loopRule replaceRule

theorem tau_quadratic :
    ∃ C : ℕ, ∀ x : ℕ, 2 ≤ x → tau x ≤ C * (Nat.log 2 x)^2 := by
  obtain ⟨C,hC⟩ := quadratic
  refine ⟨C,?_⟩
  intro x hx
  obtain ⟨a,b,p,h⟩ := hC x hx
  exact (tau_le (by omega) (runs_steps p (by omega))).trans h

end Bounds
