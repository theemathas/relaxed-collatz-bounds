import Bounds.LadderPriceLowerWindow
import Bounds.PriceSpeed
import Bounds.PriceTilt

/-! The priced shortest path has a power-saving lower tail. -/

noncomputable section
namespace Bounds.Price
open Density Real Filter

variable {r C : ℝ}

/-- No solution costs less than log₂ x, even before charging the premium. -/
theorem no_fast (hr : 0 ≤ r) (hC : 0 < C) (h : C*log 2 ≤ 1) (x : ℕ) :
    ¬ Fast r C x := by
  rintro ⟨a,b,e,w,hcost⟩
  have hx : 0 < x := by
    by_contra! h
    rw [show x = 0 by omega,Nat.cast_zero,log_zero,mul_zero] at hcost
    exact hcost.not_ge (by positivity)
  have h₀ := log_le_log (mul_pos (slope_pos a b) (Nat.cast_pos.mpr hx)) w.lower
  rw [log_mul (slope_pos _ _).ne' (by positivity),slope_log,Nat.cast_one,log_one] at h₀
  have h₃ := log_nonneg (by norm_num : (1:ℝ) ≤ 3)
  have hh : log x ≤ b*log 2 := by
    linarith only [h₀,mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) h₃]
  linarith only [hcost,mul_le_mul_of_nonneg_left hh hC.le,
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg b),show 0 ≤ r*e by positivity,
    Nat.cast_nonneg (α:=ℝ) a]

theorem lower (hr : 0 ≤ r) (hC : 0 < C)
    (hp : (C*log 2-1)/(1+C*log 3) < μ (r/(1+C*log 3))) :
    Rare 1 (Fast r C) := by
  by_cases h : C*log 2 ≤ 1
  · refine ⟨1,zero_lt_one,Eventually.of_forall fun N => ?_⟩
    rw [mass_zero (fun x _ => no_fast hr hC h x)]
    positivity
  obtain ⟨p,hp₀,hp₁⟩ := exists_between hp
  have hd := factor_pos hC.le
  have ht := price_nonneg hr hC.le
  have hpos := (div_pos (sub_pos.mpr (lt_of_not_ge h)) hd).trans hp₀
  have hgap : C*log 2 < 1+p*(1+C*log 3) := by
    linarith only [(div_lt_iff₀ hd).mp hp₀]
  exact lower_transfer hr ht hC (mul_div_cancel₀ _ hd.ne') hgap hpos.le
    (drift_half (hp₁.le.trans (μ_half _ ht))) (under_bound ht hpos hp₁)

theorem lower_speed (hr : 0 ≤ r) (hC : 0 < C) (h : C < speed r) :
    Rare 1 (Fast r C) :=
  lower hr hC ((lt_speed hr hC).mp h)

#print axioms lower
#print axioms lower_speed

end Bounds.Price
