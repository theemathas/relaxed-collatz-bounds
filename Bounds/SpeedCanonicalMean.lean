import Bounds.SpeedCanonicalSum
import Bounds.DensityPotential

/-! The variational up rate is bounded below by a pressure ratio.
Jensen's inequality here is just the exponential tangent inequality. -/

noncomputable section
namespace Bounds.SpeedCanonical
open Density Real Filter Finset

variable {p d u : ℝ}

theorem avg_exp (t : ℝ) (b : ℕ) :
    exp (t*mean b) ≤ moment b t := by
  have h (i : ℕ) : t*best b i + (1-t*mean b) ≤ exp (-(t*mean b))*exp (t*best b i) := by
    rw [←exp_add]
    linarith only [add_one_le_exp (-(t*mean b)+t*best b i)]
  have ht := avg_mono b h
  rw [avg_add,avg_const,avg_mul,avg_mul] at ht
  change t*mean b+(1-t*mean b) ≤ exp (-(t*mean b))*moment b t at ht
  rw [exp_neg,←div_eq_inv_mul] at ht
  exact (one_le_div (exp_pos _)).mp (by linarith only [ht])

theorem avg_eventually (h : μ < p) : ∀ᶠ b : ℕ in atTop, mean b ≤ p*b := by
  obtain ⟨t,c,ht,hc,hb⟩ := moment_decay h
  filter_upwards [hb] with b h'
  have hs := (avg_exp t b).trans h'
  rw [←exp_add,exp_le_exp] at hs
  apply le_of_mul_le_mul_left _ ht
  linarith only [hs,show 0 ≤ c*b by positivity]

theorem log_cost (hd : 0 < d) (hu : 0 < u) (b : ℕ) :
    exp (log (2*d)*b) * moment b (log u) =
      ∑ x ∈ range (2^b), d^b*u^best b x := by
  have hf (x : ℕ) : exp (log u * best b x) = u^best b x := by
    rw [mul_comm,exp_nat_mul,exp_log hu]
  rw [mul_comm (log _),exp_nat_mul,exp_log (by positivity),mul_pow,moment,avg]
  simp_rw [hf]
  rw [←mul_sum]
  field_simp

theorem Pressure.bound (h : Pressure d u) (hd : 0 < d) (hu : 0 < u) (hl : u < 1) :
    log (2*d) + log u * μ ≤ 0 := by
  by_contra! hv
  have ht : log u < 0 := log_neg hu hl
  have hm : μ < log (2*d)/(-log u) :=
    (lt_div_iff₀ (by linarith)).mpr (by linarith)
  obtain ⟨p,hp,hq⟩ := exists_between hm
  have hr : 0 < log (2*d)+log u*p := by
    have := (lt_div_iff₀ (by linarith : 0 < -log u)).mp hq
    linarith
  obtain ⟨K,hK,hb⟩ := h.cost hd.le hu.le
  have hs := poly_exp 1 (by positivity : 0 < 3*K+1) hr
  obtain ⟨b,ha,hc,he⟩ := ((avg_eventually hp).and
    ((tendsto_natCast_atTop_atTop.eventually hs).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))))).exists
  have h' := mul_le_mul_of_nonneg_left (avg_exp (log u) b) (exp_pos (log (2*d)*b)).le
  rw [←exp_add,log_cost hd hu] at h'
  have h₁ : (log (2*d)+log u*p)*b ≤ log (2*d)*b+log u*mean b := by
    linarith only [mul_le_mul_of_nonpos_left ha ht.le]
  have h₂ := hc.trans ((exp_le_exp.mpr h₁).trans (h'.trans (hb b)))
  rw [pow_one] at h₂
  linarith only [h₂,he,mul_le_mul_of_nonneg_right he hK]

end Bounds.SpeedCanonical
