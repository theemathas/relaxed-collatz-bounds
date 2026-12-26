import Bounds.LadderSingleWait

/-!
# A potential for the comparison with one optional exception

For a symmetric walk from k to m with level cost ν k+2, the
successive differences of the expected total cost increase by
twice that cost. Launches from zero cost at most 160. This gives
an explicit nonnegative potential, adjusted by W inside a run of
equal parity. Only finite sums are needed.
-/

namespace Bounds.Single
open RelaxedCollatz Density Finset

variable {m k x y s : ℕ}

def gap (k x y : ℕ) := k+x%2-y%2

def weight (k : ℕ) := 160+2*∑ i ∈ range k, (ν (i+1)+2)

def prefixCost (m : ℕ) := ∑ k ∈ range m, weight k

def V (m k : ℕ) := prefixCost m - prefixCost k

def F (m k x y : ℕ) :=
  if 0 < k ∧ k < m then V m k - (ν k+2) + W k x y else V m k

theorem V_last (m : ℕ) : V m m = 0 := Nat.sub_self _

@[simp] theorem F_last (m x y : ℕ) : F m m x y = 0 := by simp [F,V_last]

@[simp] theorem F_zero (m x y : ℕ) : F m 0 x y = V m 0 := by simp [F]

theorem V_begin (m : ℕ) : V m 0 ≤ 170*m^2 := by
  have hm : V m 0 = ∑ k ∈ range m, weight k := by simp [V,prefixCost]
  rw [hm]
  apply le_trans _ (show ∑ _ ∈ range m, 170*m = 170*m^2 by
    rw [sum_const,card_range,smul_eq_mul]; ring).le
  refine sum_le_sum fun k hk => ?_
  unfold weight
  have := ν_sum k
  have := mem_range.mp hk
  omega

theorem weight_succ (k : ℕ) : weight (k+1) = weight k+2*(ν (k+1)+2) := by
  unfold weight
  rw [sum_range_succ, mul_add, add_assoc]

theorem V_step (h : k < m) : V m (k+1) + weight k = V m k := by
  have hp : prefixCost (k+1) ≤ prefixCost m :=
    sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)
  have he : prefixCost (k+1) = prefixCost k + weight k := sum_range_succ _ _
  unfold V
  omega

theorem V_start (h : 0 < m) : V m 0 = V m 1+160 := by
  have := V_step h
  simpa [weight] using this.symm

theorem V_split (hk : 0 < k) (h : k < m) :
    2 * V m k = V m (k-1) + V m (k+1) + 2*(ν k+2) := by
  have h₀ := V_step h
  have h₁ := V_step (show k-1 < m by omega)
  have h₂ := weight_succ (k-1)
  rw [Nat.sub_add_cancel hk] at h₁ h₂
  omega

theorem F_eq (hk : 0 < k) (h : k < m) (x y : ℕ) :
    F m k x y + (ν k+2) = V m k + W k x y := by
  rw [F,if_pos ⟨hk,h⟩]
  have := V_split hk h
  omega

theorem F_le (m k x y : ℕ) : F m k x y ≤ V m k := by
  by_cases h : 0 < k ∧ k < m
  · have := F_eq h.1 h.2 x y
    have := W_le k x y
    omega
  rw [F,if_neg h]

theorem bit_pair (x s : ℕ) (hs : s%2 ≠ 0) :
    (x+s)%2 + x%2 = 1 := by omega

theorem odd_left (k : ℕ) (hs : s%2 ≠ 0) : (3^k*s)%2 ≠ 0 := by
  rw [Nat.mul_mod,three_pow_odd,one_mul,Nat.mod_mod]
  exact hs

theorem F_step (hk : 0 < k) (h : k < m) (hs : s%2 ≠ 0) (x y : ℕ) :
    F m (gap k x y) (step x) (step y) +
      F m (gap k (x+3^k*s) (y+s)) (step (x+3^k*s)) (step (y+s)) + 2 ≤ 2*F m k x y := by
  have h₀ := F_eq hk h x y
  have hx := bit_pair x _ (odd_left k hs)
  have hy := bit_pair y s hs
  by_cases hxy : x%2 = y%2
  · have hx' : (x+3^k*s)%2 = (y+s)%2 := by omega
    rw [gap,gap,hxy,hx',Nat.add_sub_cancel,Nat.add_sub_cancel]
    have h₁ := W_step hk hxy hs
    have h₂ := F_eq hk h (step x) (step y)
    have h₃ := F_eq hk h (step (x+3^k*s)) (step (y+s))
    omega
  have h₁ := W_jump hk hxy
  have h₂ := V_split hk h
  have h₃ := F_le m (gap k x y) (step x) (step y)
  have h₄ := F_le m (gap k (x+3^k*s) (y+s)) (step (x+3^k*s)) (step (y+s))
  by_cases hy₀ : y%2 = 0
  · rw [show gap k x y=k+1 by unfold gap; omega] at h₃
    rw [show gap k (x+3^k*s) (y+s)=k-1 by unfold gap; omega] at h₄
    rw [show gap k x y=k+1 by unfold gap; omega,
      show gap k (x+3^k*s) (y+s)=k-1 by unfold gap; omega]
    omega
  rw [show gap k x y=k-1 by unfold gap; omega] at h₃
  rw [show gap k (x+3^k*s) (y+s)=k+1 by unfold gap; omega] at h₄
  rw [show gap k x y=k-1 by unfold gap; omega,
    show gap k (x+3^k*s) (y+s)=k+1 by unfold gap; omega]
  omega

end Bounds.Single
