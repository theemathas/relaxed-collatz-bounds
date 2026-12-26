import Bounds.BudgetPolicy
import Bounds.PriceSpeed

/-! The expected-cost test at price r is equivalent to the
existence of a single policy with strict slack at that price. -/

noncomputable section
namespace Bounds.Budget
open Density Real Finset

variable {b : ℕ} {C r ρ t : ℝ}

theorem charge_mean (t : ℝ) (P : Policy b) :
    avg b (fun x => (P.a x:ℝ)+t*P.e x) = P.ups + t*P.exc := by
  simp only [avg,Policy.ups,Policy.exc,sum_add_distrib,←mul_sum,add_div,mul_div_assoc]

theorem charge_lt (hc : 0 < C) (P : Policy b) :
    P.length + r*P.exc < C*P.gain ↔
      P.ups + r/(1+C*log 3)*P.exc < (C*log 2-1)/(1+C*log 3)*b := by
  have hd := Price.factor_pos hc.le
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,lt_div_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne']
  unfold Policy.length Policy.gain
  constructor <;> intro h <;> linarith only [h]

theorem support (hr : 0 ≤ r) (hc : 0 < C) :
    Price.speed r < C ↔ ∃ b : ℕ, ∃ P : Policy b, 0 < b ∧ P.length + r*P.exc < C*P.gain := by
  let t := r/(1+C*log 3)
  have ht : 0 ≤ t := Price.price_nonneg hr hc.le
  rw [Price.speed_lt hr hc]
  constructor
  · intro h
    obtain ⟨b,hb,hb'⟩ := Price.μ_test t ht h
    obtain ⟨P,hP⟩ := Policy.optimizing t ht b
    refine ⟨b,P,hb,(charge_lt (r:=r) hc P).mpr ?_⟩
    rw [←charge_mean]
    change avg b (fun x => (P.a x:ℝ)+t*P.e x) < _
    simp_rw [hP]
    exact hb'
  rintro ⟨b,P,hb,h⟩
  have hP := (charge_lt (r:=r) hc P).mp h
  have h' : Price.mean t b ≤ P.ups + t*P.exc := by
    rw [←charge_mean]
    exact avg_mono b fun x => Price.A_le t ht (P.path x)
  exact lt_of_mul_lt_mul_right ((Price.μ_mean t ht b).trans_lt (h'.trans_lt hP))
    (Nat.cast_nonneg b)

theorem split (hr : 0 ≤ r) (hc : 0 < C) (h : Price.speed r < C) :
    ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ c + r*ρ < C ∧ Feasible c ρ := by
  obtain ⟨b,P,hb,hP⟩ := (support hr hc).mp h
  have hg : 0 < P.gain := P.gain_pos hc hb
    (by linarith only [hP,mul_nonneg hr P.exc_nonneg])
  let d := (C*P.gain-(P.length+r*P.exc))/(2*(1+r))
  have hd : 0 < d := div_pos (sub_pos.mpr hP) (by positivity)
  have he : d*(2*(1+r)) = C*P.gain-(P.length+r*P.exc) :=
    div_mul_cancel₀ _ (by positivity)
  refine ⟨(P.length+d)/P.gain,(P.exc+d)/P.gain,div_pos (add_pos (P.length_pos hb) hd) hg,
    div_pos (add_pos_of_nonneg_of_pos P.exc_nonneg hd) hg,?_,b,P,hb,?_,?_⟩
  · rw [←mul_div_assoc,←add_div,div_lt_iff₀ hg]
    linarith only [he,hP]
  · rw [div_mul_cancel₀ _ hg.ne']
    exact lt_add_of_pos_right _ hd
  rw [div_mul_cancel₀ _ hg.ne']
  exact lt_add_of_pos_right _ hd

end Bounds.Budget
