import Bounds.BudgetMix

/-! Recover strict feasibility for a hard cap from all finite prices.
If the two budgets cannot be met simultaneously, take the infimum of
the ratios (excess time)/(unused exception allowance). This is a
nonnegative separating price. -/

noncomputable section
namespace Bounds.Budget
open Real

theorem feasible {C ρ : ℝ} (hC : 0 < C) (hr : 0 < ρ)
    (h : ∀ r : ℝ, 0 ≤ r → Price.speed r < C+r*ρ) : Feasible C ρ := by
  by_contra hf
  have nonneg {b : ℕ} (P : Policy b) (hb : 0 < b) (hp : P.capDebt ρ < 0) :
      0 ≤ P.timeDebt C := by
    by_contra! ht
    exact hf ⟨b,P,hb,sub_neg.mp ht,sub_neg.mp hp⟩
  let S : Set ℝ := {z | ∃ b : ℕ, ∃ P : Policy b, 0 < b ∧ P.capDebt ρ < 0 ∧
    z = P.timeDebt C / (-P.capDebt ρ)}
  have hs : S.Nonempty := by
    obtain ⟨P,he,hg⟩ := ordinary
    have hp : P.capDebt ρ < 0 := by
      rw [Policy.capDebt,he]
      exact sub_neg.mpr (mul_pos hr hg)
    exact ⟨_,1,P,by decide,hp,rfl⟩
  have hs' : ∀ s ∈ S, 0 ≤ s := by
    rintro _ ⟨b,P,hb,hp,rfl⟩
    exact div_nonneg (nonneg P hb hp) (neg_pos.mpr hp).le
  let r := sInf S
  have hr' : 0 ≤ r := le_csInf hs hs'
  obtain ⟨b,P,hb,hp⟩ := (support hr' (by positivity)).mp (h r hr')
  have hx : P.timeDebt C + r*P.capDebt ρ < 0 := by
    unfold Policy.timeDebt Policy.capDebt
    linarith only [hp]
  by_cases he : P.capDebt ρ < 0
  · have hu : r ≤ P.timeDebt C / (-P.capDebt ρ) :=
      csInf_le ⟨0,hs'⟩ (show P.timeDebt C / (-P.capDebt ρ) ∈ S from ⟨b,P,hb,he,rfl⟩)
    linarith only [hx,(le_div_iff₀ (neg_pos.mpr he)).mp hu]
  have hg : ∀ s ∈ S, 0 ≤ P.timeDebt C + s*P.capDebt ρ := by
    rintro _ ⟨c,Q,hc,hq,rfl⟩
    by_contra! hq'
    have hv := mul_lt_mul_of_pos_right hq' (neg_pos.mpr hq)
    rw [add_mul,mul_right_comm (Q.timeDebt C / -Q.capDebt ρ),div_mul_cancel₀ _
      (neg_pos.mpr hq).ne',zero_mul] at hv
    exact hf (mix P Q hb (not_lt.mp he) (nonneg Q hc hq) hq hv)
  rcases (not_lt.mp he).eq_or_lt with he|he
  · obtain ⟨s,hs⟩ := hs
    have := hg s hs
    rw [←he] at this hx
    linarith
  have hu : -P.timeDebt C / P.capDebt ρ ≤ r := by
    apply le_csInf hs
    intro s hs
    exact (div_le_iff₀ he).mpr (by linarith only [hg s hs])
  linarith only [hx,(div_le_iff₀ he).mp hu]

end Bounds.Budget
