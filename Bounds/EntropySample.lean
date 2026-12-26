import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

/-! Finite empirical distributions indexed by an initial segment.
The law at zero sample size is the unit mass at zero. -/
noncomputable section
namespace Bounds.Levy
open Filter MeasureTheory Finset
open scoped Topology ENNReal Classical

def sample (N : ℕ) (f : ℕ → ℝ) : ProbabilityMeasure ℝ :=
  if h : N = 0 then ⟨Measure.dirac 0,inferInstance⟩ else
    ⟨(N:ℝ≥0∞)⁻¹ • ∑ i ∈ range N, Measure.dirac (f i),by
      constructor
      rw [Measure.smul_apply,Measure.finset_sum_apply]
      simp only [measure_univ,sum_const,card_range,nsmul_eq_mul,mul_one,smul_eq_mul]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast h) (by finiteness)⟩

theorem sample_char {N : ℕ} (hn : N ≠ 0) (f : ℕ → ℝ) (t : ℝ) :
    charFun (sample N f : Measure ℝ) t =
      (∑ i ∈ range N, Complex.exp (((t*f i:ℝ):ℂ)*Complex.I))/(N:ℂ) := by
  rw [charFun_apply_real,sample,dif_neg hn,ProbabilityMeasure.coe_mk,
    integral_smul_measure,integral_finset_sum_measure]
  swap
  · exact fun _ _ => integrable_dirac (by finiteness)
  simp only [integral_dirac,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_mul]
  ring

theorem sample_real {N : ℕ} (hn : N ≠ 0) (f : ℕ → ℝ) (E : Set ℝ) (hE : MeasurableSet E) :
    (sample N f : Measure ℝ).real E =
      (↑((range N).filter (fun i => f i ∈ E)).card:ℝ)/N := by
  rw [sample,dif_neg hn,ProbabilityMeasure.coe_mk,measureReal_ennreal_smul_apply,
    measureReal_def,Measure.finset_sum_apply]
  simp only [Measure.dirac_apply' _ hE,Set.indicator_apply,Pi.one_apply,Finset.sum_boole,
    ENNReal.toReal_natCast,ENNReal.toReal_inv]
  ring

end Bounds.Levy
