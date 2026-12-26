import Bounds.PowerLaw
import Bounds.OrbitPower

/-! Uniform power tail under ordinary iteration, and stretched
exponential moments of relaxed path statistics. -/
noncomputable section
namespace Bounds.Ordinary
open Real Finset Resample Density

variable {C : ℝ}

theorem visit_power (hc : benchmark < C) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ z N : ℕ,
      mass (N+1) (fun x => ¬ Meets C z x) ≤ K*N*exp (-c*z) :=
  ordinary_power hc (Resample.power hc)

theorem level_exp (hc : benchmark < C) :
    ExpMoment (fun x => level C x) :=
  level_power hc (Resample.power hc)

theorem ending_exp (hc : benchmark < C) :
    ExpMoment (fun x => stretch (suffix C x)) :=
  suffix_power hc (Resample.power hc)

theorem exception_exp : ExpMoment (fun x => stretch (exceptions x)) := by
  have hc : benchmark < benchmark + 1 := by linarith
  exact exception_power hc (Resample.power hc)

#print axioms visit_power
#print axioms level_exp
#print axioms ending_exp
#print axioms exception_exp
end Bounds.Ordinary
