import Bounds.CouplingDrift

/-! Drift at large displacements when the up counts are tied. -/
noncomputable section
namespace Bounds.Coupling
open Density Real

variable {q L p r : ℝ} {x y s b d a c : ℕ}

theorem reward_le (hu : q ≤ 1) (h : p ≤ r) : reward q L p ≤ reward q L r :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (sub_nonneg.mpr hu))

theorem joint_bound (hq : 0 ≤ q) (hu : q ≤ 1) (hs : s%2 ≠ 0)
    (ih : Bound q L b) (hac : c ≤ a)
    (h : 1000000000+amp (a-c) x y+4*((a-c:ℕ)+4:ℝ) ≤ p) :
    joint q b a c x y s ≤ (half q)^b * reward q L p :=
  (joint_le hq hu hac).trans ((ih _ _ _ _ (odd hs c)).trans
    (mul_le_mul_of_nonneg_left (reward_le hu ((pot_upper _ _ _).trans h))
      (pow_nonneg (half_pos hq).le _)))

def slope (y : ℕ) : ℝ := if y%2 = 0 then 0.71 else 1.23

theorem tie_child (hq : 0 ≤ q) (hu : q ≤ 1) (hs : s%2 ≠ 0) (ih : Bound q L b) (x y : ℕ) :
    joint q b (x%2) (y%2) (move x) (move y) s ≤
      (half q)^b * reward q L (1000000100+slope y*amp 0 x y) := by
  rcases le_total (y%2) (x%2) with h|h
  · apply joint_bound hq hu hs ih h
    have h₀ : ((x%2-y%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast show x%2-y%2 ≤ 1 by omega
    have h₁ : amp (x%2-y%2) (move x) (move y) ≤ slope y * amp 0 x y + 1 := by
      unfold slope
      split
      · exact amp_even (by assumption) (by omega)
      · exact amp_odd (by omega) (by omega)
    linarith only [h₀,h₁]
  rw [joint_symm]
  apply joint_bound hq hu hs ih h
  have h₀ : ((y%2-x%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast show y%2-x%2 ≤ 1 by omega
  rw [amp_symm x y]
  have h₁ : amp (y%2-x%2) (move y) (move x) ≤ slope y * amp 0 y x + 1 := by
    unfold slope
    by_cases h' : x%2 = 0
    · apply (amp_even (d:=0) (e:=y%2-x%2) (x:=y) h' (by omega)).trans
      split <;> linarith [amp_nonneg 0 y x]
    rw [if_neg (by omega)]
    exact amp_odd (by omega) (by omega)
  linarith only [h₀,h₁]

theorem far (hq : 0.999 ≤ q) (hu : q ≤ 1) (hs : s%2 ≠ 0)
    (ih : Bound q L b) (hl : (1-q)*L ≤ 1)
    (hf : 100000000000 ≤ amp 0 x y) :
    pair q (b+1) 0 x y s ≤ (half q)^(b+1) * reward q L (pot 0 x y) := by
  have hq₀ : 0 ≤ q := by linarith
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [pair_succ,pow_zero,one_mul,zero_add,zero_add]
  apply (add_le_add (tie_child hq₀ hu hs ih x y) (tie_child hq₀ hu hs ih (x+s) (y+s))).trans
  have hh : amp 0 (x+s) (y+s) = amp 0 x y := by simpa using amp_shift 0 x y s
  have hc : slope y + slope (y+s) = 1.94 := by
    unfold slope
    split_ifs <;> norm_num <;> omega
  rw [hh,← mul_add,pow_succ,show 2*((half q)^b*half q*reward q L (pot 0 x y)) =
    (half q)^b*((1+q)*reward q L (pot 0 x y)) by unfold half;ring]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (half_pos hq₀).le _)
  rw [pot_zero]
  have h : 2000000200+(slope y+slope (y+s))*amp 0 x y + (1+(1-q)*L) ≤
      (1+q)*(amp 0 x y + 8) := by
    rw [hc]
    linarith only [mul_le_mul_of_nonneg_right hq (amp_nonneg 0 x y),hq,hf,hl]
  unfold reward
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu)]

end Bounds.Coupling
