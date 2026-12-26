import Bounds.OrbitFinish
import Bounds.EntropyResample
import Bounds.LiftLaw
import Bounds.LadderTaoJoint

/-! Natural-density bounds for ordinary visits and for relaxed
suffixes and minimum exception counts. -/
noncomputable section
namespace Bounds.Ordinary
open Real Finset Resample Density

variable {C : ℝ}

theorem odd (hc : benchmark < C) : OddTail C :=
  Resample.iterate hc (law Tao.joint C)

theorem visits (hc : benchmark < C) (A : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ z N : ℕ,
      mass (N+1) (fun x => ¬ Meets C z x) ≤ K*N / (z+1:ℝ)^A :=
  ordinary_tail hc (odd hc) A

theorem levels (hc : benchmark < C) : Moments (level C) :=
  level_moments hc (odd hc)

theorem endings (hc : benchmark < C) : Moments (suffix C) :=
  suffix_moments hc (odd hc)

theorem exceptions_all : Moments exceptions := by
  have hc : benchmark < benchmark + 1 := by linarith
  exact exception_moments hc (odd hc)

#print axioms visits
#print axioms levels
#print axioms endings
#print axioms exceptions_all
end Bounds.Ordinary
