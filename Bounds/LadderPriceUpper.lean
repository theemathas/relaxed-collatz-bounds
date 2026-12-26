import Bounds.LadderPriceLowerCore
import Bounds.BudgetSplit
import Bounds.BudgetUpper

/-!
# Upper transfer for weighted path costs

A strict support inequality supplies simultaneously feasible rates
whose linear combination stays below the target.
-/

noncomputable section
namespace Bounds.Price
open Density Real

variable {r C : ℝ}

theorem upper_speed (hr : 0 ≤ r) (hC : 0 < C) (h : speed r < C) :
    Rare 2 (fun x => ¬ Fits r C x) := by
  obtain ⟨c,ρ,hc,hρ,hm,hf⟩ := Budget.split hr hC h
  apply (Budget.upper hc hρ hf).mono
  rintro x hn ⟨a,b,e,q,ha,he⟩
  apply hn
  refine ⟨a,b,e,q,?_⟩
  linarith only [ha,mul_le_mul_of_nonneg_left he hr,
    mul_le_mul_of_nonneg_right hm.le (log_nat_nonneg x)]

theorem upper (hr : 0 ≤ r) (hC : 0 < C)
    (hp : μ (r/(1+C*log 3)) < (C*log 2-1)/(1+C*log 3)) :
    Rare 2 (fun x => ¬ Fits r C x) :=
  upper_speed hr hC ((speed_lt hr hC).mpr hp)

#print axioms upper
#print axioms upper_speed

end Bounds.Price
