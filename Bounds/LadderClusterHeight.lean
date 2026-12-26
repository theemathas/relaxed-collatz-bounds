import Bounds.LadderClusterDigits

/-! Height and evaluation estimates for bounded polynomial products. -/

namespace Bounds.Ratio
open Polynomial Finset

variable {A B : ℤ[X]} {d H K : ℕ}

theorem Small.weaken (hA : Small A H) (h : H ≤ K) : Small A K :=
  fun i => (hA i).trans (pow_le_pow_right₀ (by decide) h)

theorem Small.product (hA : Small A H) (hB : Small B K)
    (hd : A.natDegree ≤ d) : Small (A*B) (H+d+K) := by
  intro i
  let s := range (i+1) ∩ range (d+1)
  have hs : s.card ≤ 2^d := by
    have h : s ⊆ range (d+1) := inter_subset_right
    exact (card_le_card h).trans ((card_range _).le.trans Nat.lt_two_pow_self)
  have he : (A*B).coeff i = ∑ j ∈ s, A.coeff j * B.coeff (i-j) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    symm
    apply sum_subset (show s ⊆ range i.succ from inter_subset_left)
    intro j hj hn
    have h : d < j := by
      have := mt (fun h => mem_inter.mpr ⟨hj,h⟩) hn
      exact Nat.le_of_not_lt (fun h => this (mem_range.mpr h))
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt h),zero_mul]
  rw [he]
  calc
    _ ≤ ∑ j ∈ s, |A.coeff j * B.coeff (i-j)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _j ∈ s, (2:ℤ)^H * 2^K := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hA _) (hB _) (abs_nonneg _) (by positivity)
    _ = ↑s.card * ((2:ℤ)^H*2^K) := by simp
    _ ≤ (2:ℤ)^d * (2^H*2^K) := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
    _ = _ := by rw [← pow_add,← pow_add,show d+(H+K) = H+d+K by omega]

theorem Small.power (hA : Small A H) (hd : A.natDegree ≤ d) (k : ℕ) :
    Small (A^k) (k*(H+d)) := by
  induction k with
  | zero =>
    intro i
    simp [coeff_one]
    split <;> norm_num
  | succ k ih =>
    rw [pow_succ',Nat.succ_mul,add_comm]
    exact hA.product ih hd

theorem Small.eval_le (hA : Small A H) (hd : A.natDegree ≤ d)
    {r : ℚ} (hr : |r| ≤ 3) : |eval r (rat A)| ≤ 2^(H+3*d) := by
  rw [eval_eq_sum_range,degree_rat]
  calc
    _ ≤ ∑ i ∈ range (A.natDegree+1), |(rat A).coeff i * r^i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ range (A.natDegree+1), (2:ℚ)^H * 2^(2*d) := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul,abs_pow,pow_mul]
      have h : i ≤ d := (Nat.le_of_lt_succ (mem_range.mp hi)).trans hd
      exact mul_le_mul (hA.cast i)
        ((pow_le_pow_left₀ (abs_nonneg _) (hr.trans (by norm_num : (3:ℚ) ≤ 2^2)) i).trans
          (pow_le_pow_right₀ (by norm_num) h)) (by positivity) (by positivity)
    _ = ↑(A.natDegree+1) * ((2:ℚ)^H * 2^(2*d)) := by simp
    _ ≤ (2:ℚ)^d * (2^H*2^(2*d)) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show A.natDegree+1 ≤ 2^d from hd.trans_lt Nat.lt_two_pow_self))
      (by positivity)
    _ = _ := by rw [←pow_add,←pow_add,show d+(H+2*d) = H+3*d by omega]

end Bounds.Ratio
