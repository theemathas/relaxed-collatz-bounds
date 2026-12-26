import Bounds.Descent
import Bounds.TubeLaw
import Bounds.BasinBiasMoments
import Bounds.BasinPressureConditional
import Bounds.BasinPressureUniform
import Bounds.BasinPressureWitness
import Bounds.HorizonShape
import Bounds.HorizonSpectrum
import Bounds.LadderTagStop
import Bounds.LadderTallyGaussian
import Bounds.HorizonLaw
import Bounds.WidePower
import Bounds.BasinIndependent
import Bounds.EntropyRoute
import Bounds.EntropyBias
import Bounds.LadderCap
import Bounds.EntropyLog
import Bounds.ProgressOrdinary
import Bounds.OrdinaryMoments
import Bounds.OrdinaryPower
import Bounds.EntropyArch
import Bounds.TensorCut
import Bounds.OrdinaryTest
import Bounds.EntropyGridMark
import Bounds.LadderVariable
import Bounds.Tensor
import Bounds.Intervals
import Bounds.EntropyPadic
import Bounds.ProgressionCaps
import Bounds.VariableLower
import Bounds.RidoutUniCard
import Bounds.EntropyPadicJets
import Bounds.WronskianProject
import Bounds.EntropyPrune
import Bounds.LadderPriceBudget
import Bounds.EntropyCluster
import Bounds.LadderCluster
import Bounds.Wronskian
import Bounds.BudgetOrders
import Bounds.BudgetLimit
import Bounds.EntropyJump
import Bounds.LadderSpeedEnclose
import Bounds.EntropyDual
import Bounds.PriceFlat
import Bounds.PriceWindow
import Bounds.SpeedCanonical
import Bounds.SpeedLimit
import Bounds.LadderRatioShort
import Bounds.SparseRank
import Bounds.LogBound
import Bounds.SparseSignedExceptions
import Bounds.Moment
import Bounds.SparseSignedSaving
import Bounds.TradePareto
import Bounds.TradeGap
import Bounds.SparseReverseSaving
import Bounds.Rate
import Bounds.SparseReverseSubquadratic
import Bounds.Length
import Bounds.Loops
import Bounds.LocalVerified
import Bounds.ReplaceVerified
import Bounds.Exponential
import Bounds.Lower
import Bounds.Safety
import Bounds.Additive
import Bounds.Backward
import Bounds.InvQuad
import Bounds.Signed
import Bounds.Subquadratic
import Bounds.Density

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

/-- Uniform total cost between arbitrary positive starts and unit targets.
The explicit floor-logarithm factors both vanish at the pair (1,1). -/
theorem all_pairs_quadratic :
    ∃ C : ℕ, ∀ x y : ℕ, 0 < x → y%3 ≠ 0 →
      ∃ a b : ℕ, Runs x a b y ∧ a+b ≤ C * ((Nat.log 2 x)^2 + (Nat.log 2 y)^2) := by
  obtain ⟨K,hK⟩ := quadratic
  obtain ⟨D,hD⟩ := Inverse.quadratic
  refine ⟨K+D,?_⟩
  intro x y hx hy
  have p : Within x 1 (K * (Nat.log 2 x)^2) := by
    by_cases h : x = 1
    · subst x
      exact ⟨0,0,.nil _,by omega⟩
    exact hK x (by omega)
  have q : Within 1 y (D * (Nat.log 2 y)^2) := hD y hy
  change Within x y _
  apply (p.append q).weaken
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add]
  omega

end Bounds
