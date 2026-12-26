import Bounds.LadderSingleVal

/-! Binary agreement of the two ordinary trajectories. -/

namespace Bounds.Single
open RelaxedCollatz Density Finset

variable {k x y s i : ℕ}

def step (x : ℕ) := (3^(x%2)*x + x%2)/2

theorem step_even (h : x%2 = 0) : step x = x/2 := by simp [step,h]

theorem step_odd (h : x%2 ≠ 0) : step x = (3*x+1)/2 := by
  simp [step,show x%2 = 1 by omega]

theorem step_double (x : ℕ) : 2*step x = 3^(x%2)*x+x%2 := by
  by_cases h : x%2=0
  · rw [step_even h,h,pow_zero,one_mul]; omega
  rw [step_odd h,show x%2=1 by omega,pow_one]; omega

theorem step_affine (x z : ℕ) : step (x+2*z) = step x + 3^(x%2)*z := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [Nat.mul_add,step_double,step_double,show (x+2*z)%2=x%2 by omega]
  ring

theorem step_mod (h : x%2 = y%2) (i : ℕ) :
    step x ≡ step y [MOD 2^i] ↔ x ≡ y [MOD 2^(i+1)] := by
  rw [← Nat.ModEq.mul_left_cancel_iff' (by decide : 2 ≠ 0),step_double,step_double,
    h,← pow_succ']
  constructor
  · intro ht
    have hc := ((show Nat.Coprime 2 3 by decide).pow_right (y%2)).pow_left (i+1)
    exact Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel' _ ht)
  intro ht
  exact (ht.mul_left _).add_right _

def agree (x y i : ℕ) : ℕ := if x ≡ y [MOD 2^i] then 1 else 0

@[simp] theorem agree_zero (x y : ℕ) : agree x y 0 = 1 := by simp [agree,Nat.ModEq,Nat.mod_one]

def W (k x y : ℕ) : ℕ :=
  (∑ i ∈ range (ν k), agree x y i) + 2 * agree x y (ν k)

theorem W_pos (hk : 0 < k) (x y : ℕ) : 1 ≤ W k x y := by
  have := ν_pos hk
  unfold W
  rw [show ν k = ν k - 1 + 1 by omega, sum_range_succ',agree_zero]
  omega

theorem W_le (k x y : ℕ) : W k x y ≤ ν k+2 := by
  have h (i : ℕ) : agree x y i ≤ 1 := by unfold agree; split <;> omega
  have hu : ∑ i ∈ range (ν k), agree x y i ≤ ∑ _i ∈ range (ν k), (1:ℕ) :=
    sum_le_sum fun i _ => h i
  simp at hu
  unfold W
  have := h (ν k)
  omega

theorem W_linear (hk : 0 < k) (x y : ℕ) : W k x y ≤ k+4 := by
  have := W_le k x y
  have := ν_linear hk
  omega

theorem W_jump (hk : 0 < k) (h : x%2 ≠ y%2) : W k x y = 1 := by
  have hz (i : ℕ) : agree x y (i+1) = 0 := by
    apply if_neg
    exact fun q => h (q.of_dvd (dvd_pow_self _ (by omega)))
  have := ν_pos hk
  unfold W
  rw [show ν k = ν k - 1 + 1 by omega, sum_range_succ',agree_zero]
  simp [hz]

theorem agree_shift (x y s : ℕ) (hk : 0 < k) (hi : i ≤ ν k) :
    agree (x+3^k*s) (y+s) i = agree x y i := by
  have h : 3^k*s ≡ s [MOD 2^(ν k)] := by
    have h : 1 ≡ 3^k [MOD 2^(ν k)] :=
      (Nat.modEq_iff_dvd' (pow_lt hk).le).mpr ((ν_dvd hk _).mpr le_rfl)
    simpa using h.symm.mul_right s
  have h' := h.of_dvd (pow_dvd_pow 2 hi)
  unfold agree
  simp only [show (x+3^k*s ≡ y+s [MOD 2^i]) ↔ x ≡ y [MOD 2^i] from
    ⟨h'.add_right_cancel,fun q => q.add h'⟩]

theorem W_shift (k x y s : ℕ) (hk : 0 < k) : W k (x+3^k*s) (y+s) = W k x y := by
  have he (i : ℕ) (hi : i ≤ ν k) := agree_shift x y s hk hi
  unfold W
  rw [he _ le_rfl]
  exact congrArg (· + _) (sum_congr rfl fun i hi => he i (mem_range.mp hi).le)

theorem W_one (k : ℕ) (h : x%2 = y%2) :
    W k (step x) (step y) + 1 + agree x y (ν k) =
      W k x y + 2*agree x y (ν k+1) := by
  have he (i : ℕ) : agree (step x) (step y) i = agree x y (i+1) := by
    unfold agree
    simp only [step_mod h i]
  have hs := sum_range_succ' (agree x y) (ν k)
  rw [sum_range_succ,agree_zero] at hs
  unfold W
  simp only [he]
  omega

theorem W_step_le (hk : 0 < k) (h : x%2 = y%2) :
    W k (step x) (step y) ≤ W k x y := by
  have hs := W_one k h
  have := ν_pos hk
  have he : agree x y (ν k+1) ≤ agree x y (ν k) := by
    unfold agree
    split
    · rename_i hs'
      rw [if_pos (hs'.of_dvd (pow_dvd_pow _ (by omega)))]
    omega
  have ht : agree x y (ν k) ≤ 1 := by unfold agree; split <;> omega
  omega

end Bounds.Single
