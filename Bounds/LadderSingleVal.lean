import Mathlib.NumberTheory.Multiplicity
import Bounds.PriceMeanPattern

/-!
# The waiting time parameters at each positive gap

At a gap k between two up counts, the affine inputs have
slope ratio 3^k. We bound the binary valuation of 3^k−1
and its sum over all levels.
-/

namespace Bounds.Single
open RelaxedCollatz Density Finset

variable {k i x y s : ℕ}

def ν (k : ℕ) := padicValNat 2 (3^k-1)

theorem pow_lt (hk : 0 < k) : 1 < 3^k :=
  one_lt_pow₀ (by decide) hk.ne'

theorem ν_dvd (hk : 0 < k) (i : ℕ) :
    2^i ∣ 3^k-1 ↔ i ≤ ν k :=
  padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt (pow_lt hk))

theorem ν_pos (hk : 0 < k) : 1 ≤ ν k := by
  rw [← ν_dvd hk,pow_one]
  have := three_pow_odd k
  omega

theorem ν_le (hk : 0 < k) : ν k ≤ 2+padicValNat 2 k := by
  have hk' : 0 < k*2 := by positivity
  have hh : ν k+1 ≤ ν (k*2) := by
    rw [← ν_dvd hk',pow_succ,pow_mul]
    have hsq : (3^k)^2-1 = (3^k-1)*(3^k+1) := by
      simpa [mul_comm] using Nat.sq_sub_sq (3^k) 1
    rw [hsq]
    exact Nat.mul_dvd_mul ((ν_dvd hk _).mpr le_rfl) (by have := three_pow_odd k; omega)
  have h := padicValNat.pow_two_sub_one (by decide : 1 < 3) (by decide)
    hk'.ne' ⟨k,by omega⟩
  have h₁ : padicValNat 2 (3+1) = 2 := by
    rw [show 3+1=2^2 by decide,padicValNat.pow _ (by decide),padicValNat_self]
  rw [h₁,show 3-1=2 by decide,padicValNat_self,padicValNat.mul hk.ne' (by decide),
    padicValNat_self] at h
  unfold ν at hh ⊢
  omega

theorem ν_linear (hk : 0 < k) : ν k ≤ k+2 := by
  have hl : 2^(padicValNat 2 k) ≤ k :=
    Nat.le_of_dvd hk ((padicValNat_dvd_iff_le hk.ne').mpr le_rfl)
  have := (Nat.lt_two_pow_self (n:=padicValNat 2 k)).trans_le hl
  have := ν_le hk
  omega

theorem padic_sum (k : ℕ) : ∑ i ∈ range k, padicValNat 2 (i+1) = padicValNat 2 k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,Nat.factorial_succ,padicValNat.mul (by omega) (Nat.factorial_ne_zero _),
      ih,add_comm]

theorem ν_sum (k : ℕ) : ∑ i ∈ range k, (ν (i+1)+2) ≤ 5*k := by
  apply (sum_le_sum (fun i (_ : i ∈ range k) =>
    show ν (i+1)+2 ≤ 4+padicValNat 2 (i+1) by have := ν_le (show 0 < i+1 by omega); omega)).trans
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,padic_sum]
  have := padicValNat_factorial_le 2 k
  omega

end Bounds.Single
