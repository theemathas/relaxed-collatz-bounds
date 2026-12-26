import Bounds.EntropyLevy
import Bounds.EntropySample
import Bounds.LadderNormalCLT
import Mathlib.Probability.Distributions.Gaussian.Real

/-! From a pointwise characteristic-function CLT to weak convergence
and cumulative probabilities on the same finite input samples. -/
noncomputable section
namespace Bounds.Normal
open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology NNReal Classical

def normalized (f : ℕ → ℕ) (N i : ℕ) : ℝ :=
  ((f i:ℝ)-Variable.rate*log N)/√(log N)

/-- Variance on the scale √(log N). -/
def variance : ℝ≥0 := ⟨2*V,mul_nonneg (by norm_num) V_pos.le⟩

theorem variance_eq : (variance:ℝ) = 2*(log 6)^2/(log (4/3))^3 := by
  change 2*V = _
  rw [V_eq]
  ring

theorem variance_pos : 0 < variance := by
  change (0:ℝ) < 2*V
  exact mul_pos (by norm_num) V_pos

def law : ProbabilityMeasure ℝ := ⟨gaussianReal 0 variance,inferInstance⟩

theorem law_char (t : ℝ) :
    charFun (law:Measure ℝ) t = (exp (-V*t^2):ℂ) := by
  rw [law,ProbabilityMeasure.coe_mk,charFun_gaussianReal,Complex.ofReal_exp]
  change Complex.exp (_ - (↑(2*V:ℝ):ℂ)*_ / 2) = _
  congr 1
  push_cast
  ring

def ArrayCLT (A : ℕ → ℕ → ℝ) : Prop :=
  ∀ θ : ℝ, Tendsto (fun N : ℕ =>
    (∑ x ∈ Finset.range N, Complex.exp (((θ*A N x:ℝ):ℂ)*Complex.I))/(N:ℂ))
    atTop (𝓝 ((exp (-V*θ^2):ℝ):ℂ))

theorem CLT.array {f : ℕ → ℕ} (h : CLT f) : ArrayCLT (normalized f) := by
  intro t
  simpa only [normalized,mul_div_assoc] using h t

theorem ArrayCLT.weak {A : ℕ → ℕ → ℝ} (h : ArrayCLT A) :
    Tendsto (fun N : ℕ => Levy.sample N (A N)) atTop (𝓝 law) := by
  apply Levy.weak
  · rw [show charFun (law:Measure ℝ) = (fun t => (exp (-V*t^2):ℂ)) from funext law_char]
    fun_prop
  intro t
  rw [law_char]
  apply (h t).congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  rw [Levy.sample_char hn.ne']

theorem ArrayCLT.frequency {A : ℕ → ℕ → ℝ} (h : ArrayCLT A) {E : Set ℝ}
    (hE : MeasurableSet E) (h₀ : gaussianReal 0 variance (frontier E) = 0) :
    Tendsto (fun N : ℕ => Density.mass N (fun x => A N x ∈ E) / N)
      atTop (𝓝 ((gaussianReal 0 variance).real E)) := by
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    h.weak (E:=E) h₀
  apply ((ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 variance) E)).comp ht).congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact Levy.sample_real hn.ne' (A N) E hE

theorem ArrayCLT.cdf {A : ℕ → ℕ → ℝ} (h : ArrayCLT A) (t : ℝ) :
    Tendsto (fun N : ℕ => Density.mass N (fun x => A N x ≤ t) / N)
      atTop (𝓝 ((gaussianReal 0 variance).real (Set.Iic t))) := by
  letI : NoAtoms (gaussianReal 0 variance) := noAtoms_gaussianReal variance_pos.ne'
  exact h.frequency (E:=Set.Iic t) measurableSet_Iic
    (by rw [frontier_Iic,measure_singleton])

theorem CLT.cdf {f : ℕ → ℕ} (h : CLT f) (t : ℝ) :
    Tendsto (fun N : ℕ => Density.mass N (fun x =>
      ((f x:ℝ)-Variable.rate*log N)/√(log N) ≤ t) / N)
      atTop (𝓝 ((gaussianReal 0 variance).real (Set.Iic t))) :=
  h.array.cdf t

#print axioms ArrayCLT.weak
#print axioms ArrayCLT.cdf
#print axioms CLT.cdf
end Bounds.Normal
