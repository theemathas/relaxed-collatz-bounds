import Bounds.LadderSingleSpeed
import Bounds.BudgetLimit

/-! The square-root scale for the hard exception constraint. -/

noncomputable section
namespace Bounds.Single
open Density Budget Real

variable {ρ C : ℝ}

theorem curve_saving (hr : 0 ≤ ρ) :
    5*√ρ-100*ρ ≤ 3/log (4/3)-curve ρ := by
  apply le_sub_comm.mpr
  apply curve_le
  intro r h
  have hd : 5*√ρ-(100+r)*ρ ≤ 6.25/(100+r) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg ((100+r)*√ρ-2.5),
      congrArg (fun a => a*(100+r)^2) (sq_sqrt hr)]
  linarith only [hd,price_saving h]

theorem curve_saving_small (hr : 0 ≤ ρ) (hu : ρ ≤ 1/10000) :
    4*√ρ ≤ 3/log (4/3)-curve ρ := by
  have h : √ρ ≤ 1/100 := (sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hu]⟩)
  linarith only [curve_saving hr,mul_le_mul_of_nonneg_right h (sqrt_nonneg ρ),sq_sqrt hr]

theorem curve_ceiling (hC : 0 < C)
    (hc : ∀ t : ℝ, 1 ≤ t → 1/2 - Price.μ t ≤ C/t) (hr : 0 ≤ ρ) :
    3/log (4/3)-curve ρ ≤ 2*√(1200*(1+2*C))*√ρ := by
  rcases hr.eq_or_lt with he|hp
  · rw [←he,curve_zero]
    simp
  let A := 1200*(1+2*C)
  let r := √A/√ρ
  have ha : 0 < A := by unfold A; positivity
  have hr' : 0 < r := by unfold r; positivity
  have h₀ : r*ρ = √A*√ρ := by
    have : 0 < √ρ := sqrt_pos.mpr hp
    unfold r
    field_simp
    rw [sq_sqrt hr]
  have h₁ : A/(1+r) ≤ r*ρ := by
    rw [h₀,div_le_iff₀ (by positivity)]
    have h₂ : √A*√ρ*r = A := by
      unfold r
      have : 0 < √ρ := sqrt_pos.mpr hp
      field_simp
      rw [sq_sqrt ha.le]
    linarith only [h₂,show 0 ≤ √A*√ρ by positivity]
  change _ ≤ 2*√A*√ρ
  have h₂ : 3/log (4/3)-Price.speed r ≤ A/(1+r) := price_ceiling hC hc hr'.le
  linarith only [h₀,h₁,h₂,price_le hr hr'.le]

/-- With a positive hard budget below one exception per 10000 natural
logarithm units, a uniform square-root improvement holds in density. -/
theorem hard_upper (hr : 0 < ρ) (hu : ρ < 1/10000) :
    Rare 2 (fun x => ¬ Budget.Fits (3/log (4/3)-4*√ρ) ρ x) := by
  apply upper_of_curve hr
  have h : √ρ < 1/100 := by nlinarith only [hu,sq_sqrt hr.le]
  linarith only [curve_saving hr.le,mul_lt_mul_of_pos_right h (sqrt_pos.mpr hr),sq_sqrt hr.le]

/-- A matching order for both curves under one halving-cost estimate. -/
theorem orders (h : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → 1/2 - Price.μ t ≤ C/t) :
    ∃ K : ℝ, 0 < K ∧
      (∀ r : ℝ, 0 ≤ r → (1/16)/(1+r) ≤ 3/log (4/3)-Price.speed r ∧
        3/log (4/3)-Price.speed r ≤ K/(1+r)) ∧
      (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1/10000 → 4*√ρ ≤ 3/log (4/3)-curve ρ ∧
        3/log (4/3)-curve ρ ≤ 2*√K*√ρ) := by
  obtain ⟨C,hC,hc⟩ := h
  exact ⟨1200*(1+2*C),by positivity,
    fun _ hr => ⟨price_saving_simple hr,price_ceiling hC hc hr⟩,
    fun _ hr hu => ⟨curve_saving_small hr hu,curve_ceiling hC hc hr⟩⟩

#print axioms orders
#print axioms hard_upper

end Bounds.Single
