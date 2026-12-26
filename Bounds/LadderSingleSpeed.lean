import Bounds.LadderSingle
import Bounds.PriceLimit

/-!
# Quantitative approach to the ordinary benchmark at large prices

A price r per exception in the total length corresponds to a
smaller price per exception in the halving count problem.
-/

noncomputable section
namespace Bounds.Single
open Density Real

variable {r C : ℝ}

theorem benchmark_bounds :
    10.4 ≤ benchmark ∧ benchmark ≤ 10.5 ∧
    0.143 ≤ drift (1/2) ∧ drift (1/2) ≤ 0.144 := by
  have h : 0 < log (4/3) := log_pos (by norm_num)
  unfold benchmark drift
  rw [le_div_iff₀ h,div_le_iff₀ h,log_four_thirds]
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [log_two_gt_d9,log_two_lt_d9,log_three_lower,Drift.log_three_upper]

def factor (r : ℝ) := 1+Price.speed r*log 3

theorem factor_bounds (hr : 0 ≤ r) : 1 ≤ factor r ∧ factor r ≤ 13 := by
  obtain ⟨hp,hu,-⟩ := Price.speed_spec hr
  rw [Price.response_half] at hu
  have hs : Price.speed r ≤ 10.5 := hu.trans benchmark_bounds.2.1
  have h3 := log_pos (by norm_num : (1:ℝ)<3)
  unfold factor
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hs h3.le,Drift.log_three_upper]

theorem factor_positive (hr : 0 ≤ r) : 0 < factor r :=
  zero_lt_one.trans_le (factor_bounds hr).1

theorem identity (hr : 0 ≤ r) :
    (benchmark-Price.speed r)*drift (1/2) =
      (1/2-Price.μ (r/factor r))*factor r := by
  have hb : benchmark * drift (1/2) = 1+1/2 := by
    change 3/log (4/3) * _ = _
    rw [← Price.response_half]
    exact div_mul_cancel₀ _ (drift_half le_rfl).ne'
  have h : Price.μ (r/factor r) = (Price.speed r*log 2-1)/factor r :=
    (Price.speed_spec hr).2.2
  rw [sub_mul,hb,sub_mul,h,div_mul_cancel₀ _ (factor_positive hr).ne']
  unfold factor drift
  ring

/-- A rational lower bound useful also when minimizing over prices. -/
theorem price_saving (hr : 0 ≤ r) :
    6.25/(100+r) ≤ 3/log (4/3)-Price.speed r := by
  let δ := benchmark-Price.speed r
  change _ ≤ δ
  by_cases hd : 0.0625 ≤ δ
  · exact le_trans ((div_le_iff₀ (by positivity : 0 < 100+r)).mpr (by linarith only [hr])) hd
  have hs : 10.33 ≤ Price.speed r := by
    unfold δ at hd
    linarith only [benchmark_bounds.1,hd]
  have hf : 12.25 ≤ factor r := by
    unfold factor
    linarith only [mul_le_mul_of_nonneg_right hs (log_pos (by norm_num : (1:ℝ)<3)).le,
      log_three_lower]
  have ht := div_nonneg hr (factor_positive hr).le
  have h₀ := gap_rate _ ht
  have hδ : 0 ≤ δ := by
    unfold δ benchmark
    rw [← Price.response_half]
    exact sub_nonneg.mpr (Price.speed_spec hr).2.1
  have h₁ : 1/(1360+160*(r/factor r))*12.25 ≤ δ*0.144 := by
    apply (mul_le_mul h₀ hf (by norm_num) (lt_of_lt_of_le (by positivity) h₀).le).trans
    rw [←identity hr]
    exact mul_le_mul_of_nonneg_left benchmark_bounds.2.2.2 hδ
  have h₂ : 12.25 ≤ δ*0.144*(1360+160*(r/factor r)) := by
    rw [one_div,←div_eq_inv_mul] at h₁
    exact (div_le_iff₀ (by positivity)).mp h₁
  have h₃ : 160*(r/factor r) ≤ 13.5*r := by
    rw [←mul_div_assoc,div_le_iff₀ (factor_positive hr)]
    linarith only [mul_le_mul_of_nonneg_left hf hr,hr]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ hδ,hδ,mul_nonneg hδ hr]

theorem price_saving_simple (hr : 0 ≤ r) :
    (1/16)/(1+r) ≤ 3/log (4/3)-Price.speed r := by
  refine le_trans ?_ (price_saving hr)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hr]

theorem of_decay (hC : 0 < C)
    (hc : ∀ t : ℝ, 1 ≤ t → 1/2 - Price.μ t ≤ C/t)
    {t : ℝ} (ht : 0 ≤ t) :
    (1/2-Price.μ t)*(1+t) ≤ 1+2*C := by
  rcases le_total t 1 with h|h
  · linarith only [mul_le_mul_of_nonneg_left h
      (sub_nonneg.mpr (Price.μ_half t ht)),Price.μ_nonneg t ht,hC]
  have h₁ := (le_div_iff₀ (zero_lt_one.trans_le h)).mp (hc t h)
  linarith only [h₁,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (Price.μ_half t ht))]

/-- This direction requires a bound for the halving-count problem. -/
theorem price_ceiling (hC : 0 < C)
    (hc : ∀ t : ℝ, 1 ≤ t → 1/2 - Price.μ t ≤ C/t) (hr : 0 ≤ r) :
    3/log (4/3)-Price.speed r ≤ 1200*(1+2*C)/(1+r) := by
  let δ := benchmark-Price.speed r
  have hδ : 0 ≤ δ := by
    unfold δ benchmark
    rw [← Price.response_half]
    exact sub_nonneg.mpr (Price.speed_spec hr).2.1
  have ht := div_nonneg hr (factor_positive hr).le
  have hmu := sub_nonneg.mpr (Price.μ_half _ ht)
  have hb := factor_bounds hr
  have h₁ : δ*0.143*(1+r) ≤ (1+2*C)*13^2 := by
    calc
      _ ≤ δ*drift (1/2)*(factor r+r) := by
        have := benchmark_bounds.2.2.1
        have := hb.1
        gcongr
      _ = ((1/2-Price.μ (r/factor r))*(1+r/factor r))*(factor r)^2 := by
        unfold δ
        rw [identity hr]
        have := factor_positive hr
        field_simp
      _ ≤ _ := by
        have h₁ := of_decay hC hc ht
        have := hb.2
        have := factor_positive hr
        gcongr
  apply (le_div_iff₀ (by positivity)).mpr
  change δ*(1+r) ≤ _
  linarith only [h₁,hC]

#print axioms price_saving
#print axioms price_ceiling

end Bounds.Single
