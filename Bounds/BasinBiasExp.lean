import Bounds.BasinBiasTime

/-! Exponential integrability of optimal deviations with each input's
own center and power-saving scale. -/
noncomputable section
namespace Bounds.BasinMean
open Real Density Filter Finset
open scoped Classical

def deviationRatio (k x : ℕ) : ℝ :=
  |(tau x:ℝ)-speed*log x|/(log x)^(1-1/(k:ℝ))

theorem ratio_nonneg (k x : ℕ) : 0 ≤ deviationRatio k x :=
  div_nonneg (abs_nonneg _) (rpow_nonneg (log_nat_nonneg x) _)

theorem ratio_exact (k x : ℕ) :
    deviationRatio k x*(log x)^(1-1/(k:ℝ)) = |(tau x:ℝ)-speed*log x| := by
  rcases lt_or_ge x 2 with hx|hx
  · have h : tau 1 = 0 := Nat.eq_zero_of_le_zero (tau_le (by decide) (show Steps 0 1 1 from rfl))
    rcases show x=0 ∨ x=1 by omega with rfl|rfl
    · simp [deviationRatio,tau]
    simp [deviationRatio,h]
  have hl := log_pos (show (1:ℝ)<x by exact_mod_cast hx)
  exact div_mul_cancel₀ _ (rpow_pos_of_pos hl _).ne'

private theorem uniform_quad :
    ∃ D : ℝ, 0<D ∧ ∀ x : ℕ, |(tau x:ℝ)-speed*log x| ≤ D*log x^2 := by
  obtain ⟨L,hL⟩ := quadratic_within
  have hs := speed_pos
  refine ⟨4*L+2*speed,by positivity,?_⟩
  intro x
  rcases lt_or_ge x 2 with hx|hx
  · have h : tau 1 = 0 := Nat.eq_zero_of_le_zero (tau_le (by decide) (show Steps 0 1 1 from rfl))
    rcases show x=0 ∨ x=1 by omega with rfl|rfl
    · simp [tau]
    simp [h]
  obtain ⟨a,b,p,hb⟩ := hL x hx
  have ht : (tau x:ℝ) ≤ L*(Nat.log 2 x:ℝ)^2 := by
    have hp : 0<x := by omega
    exact_mod_cast (tau_le hp (runs_steps p hp)).trans hb
  have hh := log_le_log (show (0:ℝ)<2^(Nat.log 2 x) by positivity)
    (by exact_mod_cast Nat.pow_log_le_self 2 (show x≠0 by omega) : (2:ℝ)^(Nat.log 2 x) ≤ x)
  rw [log_pow] at hh
  have hl : (Nat.log 2 x:ℝ) ≤ 2*log x := by
    linarith only [hh,mul_le_mul_of_nonneg_left log_two_gt_d9.le
      (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 x)),Nat.cast_nonneg (α:=ℝ) (Nat.log 2 x)]
  have hz := log_le_log (show (0:ℝ)<2 by norm_num) (by exact_mod_cast hx : (2:ℝ) ≤ x)
  have hg : log x ≤ 2*log x^2 := by nlinarith only [hz,log_two_gt_d9]
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hg hs.le,Nat.cast_nonneg (α:=ℝ) (tau x),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (sq_nonneg (log x))]
  linarith only [ht,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2)
    (Nat.cast_nonneg (α:=ℝ) L),mul_nonneg hs.le (sq_nonneg (log x)),
    mul_nonneg hs.le (log_nat_nonneg x)]

private theorem ratio_bound {k : ℕ} (hk : 1≤k) :
    ∃ D : ℝ, 0<D ∧ ∀ x : ℕ, deviationRatio k x ≤ D*(rad k x)^(k+1) := by
  obtain ⟨D,hD,g⟩ := uniform_quad
  refine ⟨D,hD,?_⟩
  intro x
  rcases lt_or_ge x 2 with hx|hx
  · have h : tau 1 = 0 := Nat.eq_zero_of_le_zero (tau_le (by decide) (show Steps 0 1 1 from rfl))
    have hh := rad_nonneg k x
    have hz : deviationRatio k x = 0 := by
      rcases show x=0 ∨ x=1 by omega with rfl|rfl
      · simp [deviationRatio,tau]
      simp [deviationRatio,h]
    rw [hz]
    positivity
  have hl := log_pos (show (1:ℝ)<x by exact_mod_cast hx)
  rw [deviationRatio,div_le_iff₀ (rpow_pos_of_pos hl _)]
  apply (g x).trans_eq
  rw [pow_succ (rad k x) k,rad_pow hk,rad,mul_assoc D,mul_assoc (log x),←rpow_add hl,one_div,
    show (k:ℝ)⁻¹+(1-(k:ℝ)⁻¹) = 1 by ring,rpow_one,sq]

/-- An exponential moment for a fixed positive power of the
normalized errors on the positive sample. -/
theorem tau_exponential :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ N : ℕ in atTop,
      (∑ x ∈ range N, exp (c*(deviationRatio k (x+1))^((↑(k+1:ℕ):ℝ)⁻¹))) ≤ N*C := by
  obtain ⟨k,hk,A,hA,d,hd,g⟩ := tau_rate
  obtain ⟨D,hD,h⟩ := ratio_bound hk
  let e := (↑(k+1:ℕ):ℝ)⁻¹
  have he : 0<e := by unfold e;positivity
  let c := d/D^e
  have hc : 0<c := div_pos hd (rpow_pos_of_pos hD _)
  let P (x : ℕ) := A*(log x)^(1-1/(k:ℝ)) ≤ |(tau x:ℝ)-speed*log x|
  refine ⟨k,hk,c,exp (c*A^e)+2,hc,by positivity,?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually g,eventually_ge_atTop 1] with N hn hN
  let R := rad k (N+1)
  have hb : mass (N+1) P * exp (d*R) ≤ 2*N := by
    apply (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans
    rw [mul_assoc,←exp_add,neg_mul,show -(d*rad k (N+1)) + d*R = 0 by unfold R;ring,
      exp_zero,mul_one]
    push_cast
    linarith only [show (1:ℝ)≤N by exact_mod_cast hN]
  rw [mass_eq,sum_range_succ'] at hb
  have hh := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (by split <;> norm_num : (0:ℝ) ≤ if P 0 then 1 else 0)) (exp_pos (d*R)).le).trans hb
  apply le_trans (b:=∑ x ∈ range N, (exp (c*A^e)+
    (if P (x+1) then 1 else 0)*exp (d*R)))
  · apply sum_le_sum
    intro x hx
    by_cases hp : P (x+1)
    · rw [if_pos hp,one_mul]
      apply le_trans _ (le_add_of_nonneg_left (exp_pos _).le)
      have hr : rad k (x+1) ≤ R := rpow_le_rpow (log_nat_nonneg _)
        (log_le_log (by positivity) (Nat.cast_le.mpr (Nat.succ_le_succ (mem_range.mp hx).le)))
        (by positivity)
      apply exp_le_exp.mpr
      have hi := rpow_le_rpow (ratio_nonneg _ _) (h (x+1)) he.le
      rw [mul_rpow hD.le (pow_nonneg (rad_nonneg ..) _),
        show (rad k (x+1)^(k+1))^e = rad k (x+1) from
          pow_rpow_inv_natCast (rad_nonneg ..) (by omega)] at hi
      apply (mul_le_mul_of_nonneg_left hi hc.le).trans
      rw [←mul_assoc,show c*D^e = d from div_mul_cancel₀ _ (by positivity)]
      exact mul_le_mul_of_nonneg_left hr hd.le
    rw [if_neg hp,zero_mul,add_zero,exp_le_exp]
    have hpos := log_nat_nonneg (x+1)
    have hr : deviationRatio k (x+1) ≤ A := by
      have hlt := lt_of_not_ge hp
      rw [←ratio_exact k (x+1)] at hlt
      exact le_of_not_gt (fun hg => hlt.not_ge
        (mul_le_mul_of_nonneg_right hg.le (rpow_nonneg hpos _)))
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (ratio_nonneg _ _) hr he.le) hc.le
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←sum_mul]
  linarith only [hh]

#print axioms tau_exponential
end Bounds.BasinMean
