import Bounds.RothTerms
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators

/-! The total coefficient mass of the expanded generalized Wronskian. -/

noncomputable section
namespace Bounds.Roth
open Finset Ridout Real
open scoped Classical

variable {n r : ℕ} {d : Fin (n+1) → ℕ}

private theorem two_exp (m : ℕ) : (2:ℝ)^m ≤ exp m := by
  rw [← mul_one (m:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp (1:ℝ)]) _

private theorem bin_size (v : Box d) (j : Fin (n+1) → ℕ) :
    ∏ i, (Nat.choose (v i).val (j i):ℝ) ≤ exp (∑ i, (d i:ℝ)) := by
  rw [Real.exp_sum]
  apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
  intro i _
  have h := (Nat.choose_le_two_pow (v i).val (j i)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (v i).isLt))
  apply le_trans _ (two_exp (d i))
  exact_mod_cast h

private theorem term_card (hr : r ≤ d (Fin.last n)+1) :
    (Fintype.card (Term d r) : ℝ) ≤ exp ((r:ℝ) * (2 * ∑ i, (d i:ℝ))) := by
  have hr' : (r:ℝ) ≤ exp (∑ i, (d i:ℝ)) := by
    have h := add_one_le_exp (∑ i, (d i:ℝ))
    have hh : (d (Fin.last n):ℝ) ≤ ∑ i, (d i:ℝ) :=
      single_le_sum (f:=fun i => (d i:ℝ)) (fun i _ => Nat.cast_nonneg _) (mem_univ _)
    have hu : (r:ℝ) ≤ d (Fin.last n)+1 := by exact_mod_cast hr
    linarith only [hh,h,hu]
  have hb : (Fintype.card (Box d):ℝ) ≤ exp (∑ i, (d i:ℝ)) := by
    rw [Real.exp_sum,Fintype.card_pi,Nat.cast_prod]
    refine prod_le_prod (fun _ _ => Nat.cast_nonneg _) ?_
    intro i _
    rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    exact add_one_le_exp _
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_pi_const,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,two_mul,exp_nat_mul,exp_add,mul_pow]
  apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hb _) (by positivity) (by positivity)
  exact le_trans (by exact_mod_cast Nat.factorial_le_pow r : (r.factorial:ℝ) ≤ (r:ℝ)^r)
    (pow_le_pow_left₀ (by positivity) hr' _)

private theorem term_size {c : Box d → ℤ} {H : ℝ} (hc : ∀ v, |(c v:ℝ)| ≤ exp H)
    (j : Fin r → Fin n → ℕ) (t : Term d r) :
    |(coeff c j t:ℝ)| ≤ exp (r*(H+∑ i, (d i:ℝ))) := by
  have he : |((Equiv.Perm.sign t.1:ℤ):ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign t.1) with h|h <;> simp [h]
  rw [coeff,Int.cast_mul,abs_mul,he,one_mul,Int.cast_prod,abs_prod,exp_nat_mul]
  refine (prod_le_prod (fun _ _ => abs_nonneg _)
    (g:=fun _ => exp (H+∑ i, (d i:ℝ))) ?_).trans (by simp)
  intro k _
  rw [Int.cast_mul,Int.cast_prod,abs_mul,exp_add]
  simp only [Int.cast_natCast]
  have hp : 0 ≤ ∏ i, (Nat.choose (t.2 k i).val (order j t.1 k i):ℝ) :=
    prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  rw [abs_of_nonneg hp]
  exact mul_le_mul (hc _) (bin_size _ _) hp (exp_pos _).le

theorem coeff_bound {c : Box d → ℤ} {H : ℝ} (hc : ∀ v, |(c v:ℝ)| ≤ exp H)
    (hr : r ≤ d (Fin.last n)+1) (j : Fin r → Fin n → ℕ) :
    (∑ t, |(coeff c j t:ℝ)|) ≤ exp (r * (H+4*(1+∑ i, (d i:ℝ)))) := by
  refine le_trans (sum_le_sum (fun t _ => term_size hc j t)) ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (term_card hr) (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp]
  nlinarith only [Nat.cast_nonneg (α:=ℝ) r,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (sum_nonneg (s:=univ)
      (f:=fun i => (d i:ℝ)) (fun _ _ => Nat.cast_nonneg _))]

end Bounds.Roth
