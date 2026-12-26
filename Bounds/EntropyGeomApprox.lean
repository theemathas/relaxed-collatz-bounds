import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! The centered characteristic function for one geometric delay. -/
noncomputable section
namespace Bounds.Resample.Geometric
open Complex

def γ (z : ℂ) : ℂ := (z*(2-z))⁻¹

variable {z : ℂ} {t : ℝ}

theorem denom (h : ‖z‖ = 1) : 1 ≤ ‖z*(2-z)‖ := by
  rw [norm_mul,h,one_mul]
  have h' := norm_sub_norm_le (2:ℂ) z
  rw [Complex.norm_ofNat,h] at h'
  linarith

theorem γ_le (h : ‖z‖ = 1) : ‖γ z‖ ≤ 1 := by
  rw [γ,norm_inv]
  exact inv_le_one_of_one_le₀ (denom h)

theorem γ_eq (h : ‖z‖ = 1) : z*(2-z)*γ z = 1 :=
  mul_inv_cancel₀ (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (denom h)))

theorem γ_shift (h : ‖z‖ = 1) :
    γ z = z/2*γ z + z⁻¹/2 := by
  have hz : z ≠ 0 := norm_pos_iff.mp (by rw [h];norm_num)
  apply mul_left_cancel₀ hz
  linear_combination (norm:=ring_nf) (γ_eq h)/2 - (mul_inv_cancel₀ hz)/2

theorem γ_delta (h : ‖z‖ = 1) :
    γ z - 1 = (z-1)^2 * γ z := by
  linear_combination γ_eq h

private theorem norm_arg (t : ℝ) : ‖(t:ℂ)*I‖ = |t| := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_I,mul_one]

theorem γ_taylor (ht : |t| ≤ 1) :
    ‖γ (exp (t*I)) - (Real.exp (-(t^2)):ℂ)‖ ≤ 10*|t|^3 := by
  let z := exp ((t:ℂ)*I)
  have hz : ‖z‖ = 1 := norm_exp_ofReal_mul_I _
  have ht' : ‖(t:ℂ)*I‖ ≤ 1 := (norm_arg t).trans_le ht
  have hd : ‖z-1‖ ≤ 2*|t| := by
    rw [←norm_arg t]
    exact norm_exp_sub_one_le ht'
  have hd₂ : ‖z-1-(t:ℂ)*I‖ ≤ |t|^2 := by
    rw [←norm_arg t]
    exact norm_exp_sub_one_sub_id_le ht'
  have hd₃ : ‖z-1+(t:ℂ)*I‖ ≤ 3*|t| :=
    (norm_add_le ..).trans (by linarith only [hd,norm_arg t])
  have hb : ‖(z-1-(t:ℂ)*I)*(z-1+(t:ℂ)*I)*γ z‖ ≤ 3*|t|^3 := by
    rw [norm_mul,norm_mul]
    apply (mul_le_mul (mul_le_mul hd₂ hd₃ (norm_nonneg _) (by positivity))
      (γ_le hz) (norm_nonneg _) (by positivity)).trans
    exact le_of_eq (by ring)
  have hc : ‖γ z-1‖ ≤ 4*|t|^2 := by
    rw [γ_delta hz,norm_mul,norm_pow]
    apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hd 2)
      (γ_le hz) (norm_nonneg _) (by positivity)).trans
    exact le_of_eq (by ring)

  have hd₄ : ‖(t:ℂ)^2*(γ z-1)‖ ≤ 4*|t|^4 := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left hc (sq_nonneg |t|)).trans
    exact le_of_eq (by ring)
  have he : ‖(Real.exp (-(t^2)):ℂ)-1+(t:ℂ)^2‖ ≤ |t|^4 := by
    rw [←Complex.ofReal_pow,←Complex.ofReal_one,←Complex.ofReal_sub,
      ←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,←sub_neg_eq_add]
    have hq : |-(t^2)| ≤ 1 := by
      rw [abs_neg,abs_pow]
      exact pow_le_one₀ (abs_nonneg _) ht
    apply (Real.abs_exp_sub_one_sub_id_le hq).trans
    rw [neg_sq,←pow_mul,show 2*2=4 by decide,Even.pow_abs (by decide : Even 4)]
  have h₁ : γ z - (Real.exp (-(t^2)):ℂ) =
      (z-1-(t:ℂ)*I)*(z-1+(t:ℂ)*I)*γ z - (t:ℂ)^2*(γ z-1)
        - ((Real.exp (-(t^2)):ℂ)-1+(t:ℂ)^2) := by
    rw [mul_comm (z-1-(t:ℂ)*I),←sq_sub_sq,mul_pow,I_sq]
    linear_combination γ_delta hz
  change ‖γ z - _‖ ≤ _
  rw [h₁]
  apply (norm_sub_le ..).trans
  apply (add_le_add (norm_sub_le ..) he).trans
  have h₂ := pow_le_pow_of_le_one (abs_nonneg t) ht (show 3 ≤ 4 by decide)
  linarith only [h₂,hb,hd₄,show 0 ≤ |t|^3 by positivity]

theorem power {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (d : ℕ) :
    ‖x^d - y^d‖ ≤ d*‖x-y‖ := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show x^(d+1)-y^(d+1)=(x^d-y^d)*x+y^d*(x-y) by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,norm_pow,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy))

end Bounds.Resample.Geometric
