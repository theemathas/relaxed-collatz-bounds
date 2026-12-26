import Bounds.LadderTaoCollision

/-! Uniform truncations for prefix length, up count and offset. -/

noncomputable section
namespace Bounds.Tao
open Finset

def layers (R : ℕ) : ℕ := 8*R/5+1
def q₀ : ℝ := (1103/1107)

theorem layers_lower (R : ℕ) : (3:ℕ)^R ≤ 2^(layers R) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  rw [←pow_mul,←pow_mul,mul_comm R,pow_mul]
  apply le_trans (Nat.pow_le_pow_left (by decide : 3^5 ≤ (2:ℕ)^8) R)
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold layers;omega)

variable {j l P R : ℕ}

private theorem leading_exp (hl : l ≤ layers R) (hj : 7*R ≤ 8*j) :
    ((17:ℝ)/16)^l ≤ 2*q₀^R*(9/8)^j := by
  have h₁ : ((17:ℝ)/16)^l ≤ 2*(1103/1000)^R := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 5≠0)).mp
    rw [←pow_mul,mul_pow,←pow_mul,mul_comm R,pow_mul (1103/1000:ℝ)]
    apply le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 17/16)
      (show l*5 ≤ 5+8*R from by unfold layers at hl;omega))
    rw [pow_add,pow_mul]
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) (by norm_num) R)
      (by positivity) (by positivity)
  have h₂ : ((1107:ℝ)/1000)^R ≤ (9/8)^j := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 8≠0)).mp
    rw [←pow_mul,←pow_mul,mul_comm R,pow_mul]
    apply le_trans (pow_le_pow_left₀ (by positivity)
      (by norm_num : ((1107:ℝ)/1000)^8 ≤ (9/8)^7) R)
    rw [←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hq : 0 < q₀ := by norm_num [q₀]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*q₀^R))
  rwa [mul_assoc,←mul_pow,show q₀*(1107/1000)=1103/1000 by norm_num [q₀]]

theorem leading (hl : l ≤ layers R) (hj : 7*R ≤ 8*j) :
    (((range l).powersetCard j).card:ℝ) ≤ 2*q₀^R*2^l := by
  have h₁ : (((range l).powersetCard j).card:ℝ) * (9/8)^j ≤ (1+9/8)^l := by
    rw [←sum_growth,←nsmul_eq_mul,←sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s:=(range l).powersetCard j)
      (by intro v hv; exact mem_powerset.mpr (mem_powersetCard.mp hv).1)
      (fun _ _ _ => by positivity))
    exact sum_le_sum fun v hv => by rw [(mem_powersetCard.mp hv).2]
  have h₂ := mul_le_mul_of_nonneg_left (leading_exp hl hj) (by positivity : 0 ≤ (2:ℝ)^l)
  rw [←mul_pow,show (2:ℝ)*(17/16)=1+9/8 by norm_num] at h₂
  apply le_of_mul_le_mul_right _ (show 0 < (9/8:ℝ)^j by positivity)
  linarith only [h₁,h₂]

def discarded (l j P : ℕ) := ((range l).powersetCard j).filter fun v => 2^l*P < value v

theorem discarded_card (l j : ℕ) (hP : 0<P) :
    ((discarded l j P).card:ℝ) ≤ (l:ℝ)/P*2^l := by
  have h₁ : ((discarded l j P).card:ℝ) * (2^l*P) ≤ l*4^l := by
    rw [←nsmul_eq_mul,←sum_const]
    apply le_trans _ (sum_value l)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s:=discarded l j P)
      (by intro v hv; exact mem_powerset.mpr (mem_powersetCard.mp (mem_filter.mp hv).1).1)
      (fun _ _ _ => by positivity))
    exact sum_le_sum fun v hv => by exact_mod_cast (mem_filter.mp hv).2.le
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^l*P by positivity)
  apply h₁.trans
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity),
    show (4:ℝ)=2*2 by norm_num,mul_pow]
  exact le_of_eq (by ring)

end Bounds.Tao
