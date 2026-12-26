import Bounds.CouplingFar

/-! Reserve a fixed premium at each bounded positive displacement.
A single shorter displacement among eight children suffices. -/

noncomputable section
namespace Bounds.Coupling
open Real Finset Density

def cap (D : ℕ) : ℝ := 1000000100+27*((D:ℝ)+2)
def reserve (D l : ℕ) : ℝ := 100*cap D*16^(D-l)
def bank (D : ℕ) := reserve D 0

def Near (q : ℝ) (D b : ℕ) :=
  ∀ x y s : ℕ, x ≤ y → y-x ≤ D → s%2 ≠ 0 →
    pair q b 0 x y s ≤ half q ^ b * reward q (bank D) (-reserve D (y-x))

variable {D b j i k l : ℕ} {q : ℝ}

theorem cap_big (D : ℕ) : 10 ≤ cap D := by
  unfold cap
  linarith [Nat.cast_nonneg (α:=ℝ) D]

theorem reserve_big (D l : ℕ) : cap D+10 ≤ reserve D l := by
  have := cap_big D
  have h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 16) (n:=D-l)
  unfold reserve
  linarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ cap D)]

theorem reserve_le (D l : ℕ) : reserve D l ≤ bank D := by
  have : 0 < cap D := by unfold cap; positivity
  unfold bank reserve
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem reserve_step (h : k < l) (hl : l ≤ D) :
    16*reserve D l ≤ reserve D k := by
  have : 0 < cap D := by unfold cap; positivity
  unfold reserve
  rw [mul_left_comm,← pow_succ']
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem reward_reserve (hu : q ≤ 1) (hl : (1-q)*bank D ≤ 1) (l : ℕ) :
    1 ≤ reward q (bank D) (-reserve D l) ∧ reward q (bank D) (-reserve D l) ≤ 2 := by
  have h : 0 ≤ reserve D l := by unfold reserve cap; positivity
  unfold reward
  constructor
  · rw [← sub_eq_add_neg]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (reserve_le ..)))
  linarith only [hl,mul_nonneg (sub_nonneg.mpr hu) h]

theorem swallow (hq : 0 ≤ q) (hu : q ≤ 1) (hl : (1-q)*bank D ≤ 1)
    (hj : j ≤ 3) (l : ℕ) :
    reward q (bank D) (-reserve D l) - 6*(1-q) ≤
      half q ^ j * reward q (bank D) (-reserve D l) := by
  have hh : 1-3*(1-q) ≤ half q ^ j := by
    apply le_trans _ (pow_le_pow_of_le_one (half_pos hq).le (half_le hu) hj)
    unfold half
    linarith only [sub_nonneg.mpr hu,
      mul_nonneg (sq_nonneg (1-q)) (by linarith : 0 ≤ q+5)]
  obtain ⟨h₁,h₂⟩ := reward_reserve hu hl l
  linarith only [mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ reward q (bank D) (-reserve D l)),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hu)]

theorem too_short (hq : 0 ≤ q) (hu : q ≤ 1) (hl : (1-q)*bank D ≤ 1)
    (hj : b ≤ 3) (hl' : 0 < l) (hD : l ≤ D) :
    1 ≤ half q ^ b * reward q (bank D) (-reserve D l) := by
  apply le_trans _ (swallow hq hu hl hj l)
  have h : 6 ≤ bank D - reserve D l := by
    unfold bank
    linarith [reserve_step hl' hD,reserve_big D l,cap_big D]
  unfold reward
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu)]

theorem absorb_avg {f : ℕ → ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (hl : (1-q)*bank D ≤ 1)
    (hj : j ≤ 3) (hi : i < 2^j) (h : k < l) (hD : l ≤ D)
    (hb : ∀ z, f z ≤ half q ^ b * reward q (bank D) (cap D))
    (hf : f i ≤ half q ^ b * reward q (bank D) (-reserve D k)) :
    avg j f ≤ half q ^ (j+b) * reward q (bank D) (-reserve D l) := by
  let B := half q ^ b * reward q (bank D) (cap D)
  have hh := single_le_sum (f:=fun z => B-f z) (fun z _ => sub_nonneg.mpr (hb z))
    (mem_range.mpr hi)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hh
  have hc : 0 ≤ cap D := le_trans (by norm_num) (cap_big D)
  have hstep : (2:ℝ)^j*(reserve D l+cap D+6) ≤ reserve D k+cap D := by
    have h₁ : (2:ℝ)^j ≤ 8 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj).trans (by norm_num)
    have h₂ := reserve_big D l
    linarith only [h₂,hc,reserve_step h hD,mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ reserve D l+cap D+6 by linarith)]
  rw [pow_add,mul_comm (half q ^ j),mul_assoc]
  have hp := pow_nonneg (half_pos hq).le b
  apply le_trans _ (mul_le_mul_of_nonneg_left (swallow hq hu hl hj l) hp)
  rw [avg,div_le_iff₀ (by positivity)]
  unfold B reward at *
  linarith only [hh,hf,mul_le_mul_of_nonneg_left hstep (mul_nonneg hp (sub_nonneg.mpr hu))]

end Bounds.Coupling
