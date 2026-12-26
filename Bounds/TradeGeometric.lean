import Bounds.TradeVisits

/-! A uniform exponentially decreasing majorant after division by the
size of the octave. All exponents here are absolute. -/

noncomputable section
namespace Bounds.Trade
open Density Real Finset

def decay := exp (-(1/100))
def constant (K : ℕ) : ℝ := 27000000 * (6+2*((K:ℝ)+1))

theorem decay_pos : 0 < decay := exp_pos _
theorem decay_lt : decay < 1 := exp_lt_one_iff.mpr (by norm_num)

theorem constant_pos (K : ℕ) : 0 < constant K := by unfold constant; positivity

private theorem small_aux (h : ℕ) :
    (3:ℝ)^(3*h/5) * exp (1/50)^h ≤ 2^h := by
  have h0 : (exp (1/50)) ≤ 50/49 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have h₁ : (3:ℝ)^3 * exp (1/50)^5 ≤ 2^5 := by
    calc
      _ ≤ (3:ℝ)^3 * (50/49)^5 := by gcongr
      _ ≤ _ := by norm_num
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul]
  calc
    _ ≤ (3:ℝ)^(3*h) * exp (1/50)^(5*h) := by
      rw [mul_comm h 5]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ = (3^3 * exp (1/50)^5)^h := by rw [pow_mul,pow_mul,mul_pow]
    _ ≤ (2^5)^h := pow_le_pow_left₀ (by positivity) h₁ _
    _ = 2^(h*5) := by rw [←pow_mul,mul_comm h]

theorem small_le (h : ℕ) :
    (small h:ℝ) ≤ 3 * (2^h * exp (-(1/50)*h)) := by
  unfold small
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [neg_mul,exp_neg,mul_comm (1/50:ℝ),exp_nat_mul,←div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr (small_aux h)

theorem major_le (K h : ℕ) :
    major K h ≤ constant K * decay^h * 2^h := by
  let r : ℝ := 2^h * exp (-(1/50)*h)
  have hr : 1 ≤ r := by
    have := small_le h
    have h₀ : (3:ℝ) ≤ small h := by
      unfold small
      push_cast
      exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
    change 1 ≤ 2^h * exp (-(1/50)*h)
    linarith only [this,h₀]
  let p := (h:ℝ)+1
  have hp : 1 ≤ p := by unfold p; linarith [Nat.cast_nonneg (α:=ℝ) h]
  have h₁ : 1 ≤ p^3 := one_le_pow₀ hp
  have h₂ : p ≤ p^3 := by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 3)
  have h₃ : (K*p^2+1)*(2*(h:ℝ)+1) ≤ 2*(K+1:ℝ)*p^3 := by
    calc
      _ ≤ (K*p^2+p^2)*(2*p) := by
        have : 1 ≤ p^2 := one_le_pow₀ hp
        gcongr
        unfold p
        linarith
      _ = _ := by ring
  have h₄ : p^3 ≤ 27000000 * exp ((1/100)*h) := by
    have h₅ : p ≤ 100*exp ((1/300)*h) * 3 := by
      unfold p
      linarith [add_one_le_exp ((1/300)*h)]
    have h₆ : p ≤ 300*exp ((1/300)*h) := by linarith
    apply (pow_le_pow_left₀ (by positivity) h₆ 3).trans
    rw [mul_pow,← exp_nat_mul]
    norm_num
    exact le_of_eq (by ring_nf)
  have h₅ : exp ((1/100)*h)*r = decay^h * 2^h := by
    unfold r decay
    rw [mul_left_comm,← exp_add,← exp_nat_mul,mul_comm ((2:ℝ)^h)]
    congr 2
    ring
  unfold major
  calc
    _ ≤ 3*r + p*(3*r) + 2*(K+1:ℝ)*p^3 :=
      add_le_add (add_le_add (le_of_eq (mul_assoc ..))
        (mul_le_mul_of_nonneg_left (small_le h) (by positivity))) h₃
    _ ≤ 3*r*p^3 + p^3*(3*r) + 2*(K+1:ℝ)*p^3*r :=
      add_le_add (add_le_add (le_mul_of_one_le_right (by positivity) h₁)
        (mul_le_mul_of_nonneg_right h₂ (by positivity))) (le_mul_of_one_le_right (by positivity) hr)
    _ = (6+2*((K:ℝ)+1))*p^3*r := by ring
    _ ≤ (6+2*((K:ℝ)+1))*(27000000 * exp ((1/100)*h))*r := by gcongr
    _ = _ := by unfold constant; rw [mul_assoc _ (decay^h),← h₅]; ring

end Bounds.Trade
