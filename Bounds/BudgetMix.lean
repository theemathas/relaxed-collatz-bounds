import Bounds.BudgetSplit

/-! Rational mixing realized by finite concatenations. A strict
negative combination can always be implemented by integer repetitions
with enough slack to absorb rounding. -/

noncomputable section
namespace Bounds.Budget
open Density Real

variable {C ρ : ℝ} {b c : ℕ}

def Policy.timeDebt (P : Policy b) (C : ℝ) := P.length - C*P.gain
def Policy.capDebt (P : Policy b) (ρ : ℝ) := P.exc - ρ*P.gain

theorem exists_mix {d e g h : ℝ} (he : 0 ≤ e) (hg : 0 ≤ g) (hh : h < 0)
    (hx : d*(-h)+g*e < 0) :
    ∃ m n : ℕ, 0 < m ∧ m*d+n*g < 0 ∧ m*e+n*h < 0 := by
  have hh' := neg_pos.mpr hh
  have hpos := neg_pos.mpr hx
  obtain ⟨m,hm⟩ := exists_nat_gt ((-h)*g/(-(d*(-h)+g*e)))
  have hm' : 0 < m := by
    exact_mod_cast (div_nonneg (mul_nonneg hh'.le hg) hpos.le).trans_lt hm
  let x := m*e/(-h)
  have hn : 0 ≤ x := by unfold x; positivity
  have h₁ := Nat.floor_le hn
  have h₂ := Nat.lt_floor_add_one x
  unfold x at h₁ h₂
  refine ⟨m,⌊x⌋₊+1,hm',?_,?_⟩
  · apply lt_of_mul_lt_mul_right _ hh'.le
    push_cast
    unfold x
    linarith only [(div_lt_iff₀ hpos).mp hm,
      mul_le_mul_of_nonneg_right ((le_div_iff₀ hh').mp h₁) hg]
  push_cast
  unfold x
  linarith only [(div_lt_iff₀ hh').mp h₂]

theorem mix (P : Policy b) (Q : Policy c) (hb : 0 < b)
    (he : 0 ≤ P.capDebt ρ) (hg : 0 ≤ Q.timeDebt C) (hh : Q.capDebt ρ < 0)
    (hx : P.timeDebt C * (-Q.capDebt ρ)+Q.timeDebt C * P.capDebt ρ < 0) :
    Feasible C ρ := by
  obtain ⟨m,n,hm,h₁,h₂⟩ := exists_mix he hg hh hx
  refine ⟨_,(P.copies m).append (Q.copies n),by positivity,?_,?_⟩
  · simp only [Policy.timeDebt,Policy.length,Policy.gain,Policy.append_ups,
      Policy.copies_ups,Nat.cast_add,Nat.cast_mul] at h₁ ⊢
    linarith only [h₁]
  simp only [Policy.capDebt,Policy.gain,Policy.append_ups,Policy.append_exc,
    Policy.copies_ups,Policy.copies_exc,Nat.cast_add,Nat.cast_mul] at h₂ ⊢
  linarith only [h₂]

theorem ordinary : ∃ P : Policy 1, P.exc = 0 ∧ 0 < P.gain := by
  let P : Policy 1 := {
    a := fun x => x%2
    e := fun _ => 0
    y := fun x => if x%2=0 then x/2 else (3*x+1)/2
    path := by
      intro x
      split
      next h =>
        rw [h]
        have p := Trace.down (Trace.nil (x/2))
        rwa [show 2*(x/2)=x by omega] at p
      next h =>
        rw [show x%2=1 by omega]
        have p := Trace.down (Trace.nil ((3*x+1)/2))
        rw [show 2*((3*x+1)/2)=3*x+1 by omega] at p
        simpa [h] using p.up
    lift_a := fun x j => by simp
    lift_e := fun _ _ => rfl
    lift_y := by
      intro x j
      rw [pow_one,show (x+2*j)%2=x%2 by omega]
      by_cases h : x%2=0
      · rw [if_pos h,if_pos h,h,pow_zero]
        omega
      rw [if_neg h,if_neg h,show x%2=1 by omega,pow_one]
      omega
  }
  have ha : P.ups = 1/2 := by norm_num [P,Policy.ups,avg,Finset.sum_range_succ]
  refine ⟨P,by simp [P,Policy.exc,avg_const],?_⟩
  simpa [Policy.gain,ha,drift] using (drift_half (p:=1/2) le_rfl)

end Bounds.Budget
