import Bounds.RothBasic
import Mathlib.Tactic.LinearCombination

/-! Multiplying binomial coordinate tests adds their orders. -/
noncomputable section
namespace Bounds.Roth
open Finset
open scoped Classical

private lemma next (n k : ℕ) : (Nat.choose n (k+1) : ℚ)*((k:ℚ)+1) =
    (Nat.choose n k : ℚ)*((n:ℚ)-k) := by
  by_cases h : k ≤ n
  · exact_mod_cast Nat.choose_succ_right_eq n k
  simp [Nat.choose_eq_zero_of_lt (not_le.mp h),Nat.choose_eq_zero_of_lt
    (show n < k+1 by omega)]

variable {U ι : Type} [Fintype U] [Fintype ι]

theorem double_choose (c : U → ℚ) (m : U → ℕ) (k l : ℕ)
    (h : (∑ a, c a * (Nat.choose (m a) k:ℚ) * Nat.choose (m a) l) ≠ 0) :
    ∃ j, j ≤ k+l ∧ (∑ a, c a * (Nat.choose (m a) j:ℚ)) ≠ 0 := by
  induction k generalizing l with
  | zero => exact ⟨l, by omega, by simpa using h⟩
  | succ k ih =>
    by_cases hl : (∑ a, c a * (Nat.choose (m a) k:ℚ) * Nat.choose (m a) l) = 0
    · apply (ih (l+1) ?_).imp
      · rintro j ⟨hj,h⟩; exact ⟨by omega,h⟩
      intro hz
      apply mul_ne_zero h (by positivity : (k:ℚ)+1 ≠ 0)
      calc
        _ = (∑ a, c a * (Nat.choose (m a) k:ℚ) * Nat.choose (m a) (l+1))*((l:ℚ)+1) +
            (∑ a, c a * (Nat.choose (m a) k:ℚ) * Nat.choose (m a) l)*((l:ℚ)-k) := by
          rw [sum_mul,sum_mul,sum_mul,← sum_add_distrib]
          apply sum_congr rfl
          intro a _
          linear_combination c a * Nat.choose (m a) l * next (m a) k -
            c a * Nat.choose (m a) k * next (m a) l
        _ = 0 := by rw [hz,hl]; ring
    · obtain ⟨j,hj,hh⟩ := ih _ hl
      exact ⟨j,by omega,hh⟩

def bin (m j : ι → ℕ) : ℚ := ∏ i, (Nat.choose (m i) (j i) : ℚ)

private lemma reduce (c : U → ℚ) (m : U → ι → ℕ) (k l : ι → ℕ) (S : Finset ι)
    (h : (∑ a, c a * ∏ i ∈ S,
      ((Nat.choose (m a i) (k i):ℚ) * Nat.choose (m a i) (l i))) ≠ 0) :
    ∃ j : ι → ℕ, (∀ i, j i ≤ k i+l i) ∧
      (∑ a, c a * ∏ i ∈ S, (Nat.choose (m a i) (j i):ℚ)) ≠ 0 := by
  induction S using Finset.induction_on generalizing c with
  | empty => exact ⟨0,fun i => Nat.zero_le _,by simpa using h⟩
  | @insert i S hi ih =>
    let u (a : U) (t : ι) := (Nat.choose (m a t) (k t):ℚ) * Nat.choose (m a t) (l t)
    obtain ⟨j,hj,hj'⟩ := double_choose (fun a => c a * ∏ t ∈ S, u a t)
      (fun a => m a i) (k i) (l i) (by
        convert h using 1
        apply sum_congr rfl
        intro a _
        rw [prod_insert hi]
        unfold u
        ring)
    obtain ⟨p,hp,hp'⟩ := ih (fun a => c a * Nat.choose (m a i) j) (by
      convert hj' using 1
      apply sum_congr rfl
      intro a _
      unfold u
      ring)
    refine ⟨Function.update p i j,fun t => ?_,?_⟩
    · by_cases ht : t=i
      · subst t; simpa using hj
      simpa [Function.update_of_ne ht] using hp t
    convert hp' using 1
    apply sum_congr rfl
    intro a _
    rw [prod_insert hi,Function.update_self,←mul_assoc]
    refine congrArg (_ * ·) (prod_congr rfl fun t ht => ?_)
    rw [Function.update_of_ne (ne_of_mem_of_not_mem ht hi)]

theorem reduce_bin {c : U → ℚ} {m : U → ι → ℕ} {k l : ι → ℕ}
    (h : (∑ a, c a * bin (m a) k * bin (m a) l) ≠ 0) :
    ∃ j : ι → ℕ, (∀ i, j i ≤ k i+l i) ∧ (∑ a, c a * bin (m a) j) ≠ 0 := by
  exact reduce c m k l univ (by simpa [bin,prod_mul_distrib,mul_assoc] using h)

end Bounds.Roth
