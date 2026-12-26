import Bounds.LadderSigns
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# A quantitative estimate from bounded variation

For a signed sequence with at most e cuts, its kth binomial moment is
controlled by the preceding e + 1 moments. A factorial estimate on the
product of cut factors avoids a loss of a power of n at every cut.
-/

namespace Bounds.Ladder
open Finset

private theorem left_lower (i : ℕ) :
    ((i+1).factorial : ℚ) ≤ ∏ t ∈ range (i+1), |cut t i| := by
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
      ← prod_range_reflect (fun t => |cut t i|)]
  apply prod_le_prod (by intros; positivity)
  intro t ht
  have h := mem_range.mp ht
  simp only [Nat.add_sub_cancel]
  apply le_trans _ (neg_le_abs _)
  unfold cut
  rw [Nat.cast_sub (by omega)]
  push_cast
  linarith [show (t:ℚ) ≤ i by exact_mod_cast Nat.le_of_lt_succ h]

private theorem right_lower (i m : ℕ) :
    (m.factorial : ℚ) ≤ ∏ t ∈ range m, |cut (i+1+t) i| := by
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  apply prod_le_prod (by intros; positivity)
  intro t _
  apply le_trans _ (le_abs_self _)
  unfold cut
  push_cast
  linarith [show (0:ℚ) ≤ t by positivity]

private theorem full_lower {i n : ℕ} (hi : i < n) :
    (n.factorial : ℚ) ≤ 2^n * |weight (range n) i| := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [weight, abs_prod, prod_range_add]
  calc
    _ = (((i+1+m).choose (i+1) : ℚ) * (↑(i+1).factorial * ↑m.factorial)) := by
      norm_cast
      rw [← Nat.mul_assoc]
      simpa using (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (i+1) m)).symm
    _ ≤ _ := mul_le_mul (by exact_mod_cast Nat.choose_le_two_pow _ _)
      (mul_le_mul (left_lower i) (right_lower i m) (by positivity)
        (prod_nonneg (fun _ _ => abs_nonneg _))) (by positivity) (by positivity)

private theorem pow_le_fac (n : ℕ) :
    (8*n:ℚ)^n ≤ 2^(5*n) * n.factorial := by
  suffices h : (8*n)^n ≤ 2^(5*n) * n.factorial by exact_mod_cast h
  have ha : n ^ n ≤ 2^(n+n) * n.factorial := by
    apply le_of_mul_le_mul_left _ (Nat.factorial_pos n)
    calc
      _ ≤ n.factorial * (n+1)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ (n+n).factorial := Nat.factorial_mul_pow_le_factorial
      _ = (n+n).choose n * n.factorial * n.factorial :=
        (Nat.add_choose_mul_factorial_mul_factorial n n).symm
      _ ≤ 2^(n+n) * n.factorial * n.factorial :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
      _ = _ := by ac_rfl
  calc
    _ = 8^n * n^n := mul_pow _ _ _
    _ ≤ 8^n * (2^(n+n)* n.factorial) := Nat.mul_le_mul_left _ ha
    _ = _ := by
      rw [← mul_assoc, show (8:ℕ) = 2^3 by decide, ← pow_mul, ← pow_add]
      congr 2
      omega

private theorem cut_upper {n i t : ℕ} (ht : t < n) (hi : i < n) :
    |cut t i| ≤ (4*n : ℚ) := by
  have ht' : (t:ℚ)+1 ≤ n := by exact_mod_cast ht
  have hi' : (i:ℚ)+1 ≤ n := by exact_mod_cast hi
  unfold cut
  apply abs_le.mpr
  constructor <;> linarith [show (0:ℚ) ≤ t by positivity,show (0:ℚ) ≤ i by positivity]

private theorem weight_lower {S : Finset ℕ} {i n : ℕ}
    (hS : S ⊆ range n) (hi : i < n) :
    (8*n : ℚ)^S.card ≤ 2^(6*n) * |weight S i| := by
  have hn : 0 < n := by omega
  have hprod : |weight (range n \ S) i| ≤ (8*n:ℚ)^(range n \ S).card := by
    rw [weight, abs_prod, ← prod_const]
    apply prod_le_prod (fun _ _ => abs_nonneg _)
    intro t ht
    have hp := cut_upper (mem_range.mp (mem_sdiff.mp ht).1) hi
    linarith [show (0:ℚ) ≤ n by positivity]
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < (8*n:ℚ)^(range n \ S).card by positivity)
  rw [← pow_add, card_sdiff_add_card_eq_card hS,card_range]
  calc
    _ ≤ (2:ℚ)^(5*n) * n.factorial := pow_le_fac _
    _ ≤ 2^(5*n) * (2^n * |weight (range n) i|) :=
      mul_le_mul_of_nonneg_left (full_lower hi) (by positivity)
    _ = 2^(6*n) * (|weight (range n \ S) i| * |weight S i|) := by
      rw [← mul_assoc,← pow_add,show 5*n+n=6*n by omega, ← abs_mul]
      unfold weight
      rw [prod_sdiff hS]
    _ ≤ 2^(6*n) * ((8*n:ℚ)^(range n \ S).card * |weight S i|) := by gcongr
    _ = _ := by ring

private theorem cut_choose (i t j : ℕ) :
    cut t i * i.choose j = cut t j * i.choose j -
      2*((j:ℚ)+1) * i.choose (j+1) := by
  have h : ((i:ℚ)+1) * i.choose j =
      ((i.choose j:ℚ)+i.choose (j+1)) * (j+1:ℚ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq i j).trans
      (by rw [Nat.choose_succ_succ'])
  unfold cut
  linarith

private def weighted (n : ℕ) (x : ℕ → ℚ) (S : Finset ℕ) (j : ℕ) : ℚ :=
  ∑ i ∈ range n, x i * weight S i * i.choose j

private theorem weighted_step {S : Finset ℕ} {t : ℕ} (ht : t ∉ S)
    (n j : ℕ) (x : ℕ → ℚ) :
    weighted n x (insert t S) j = cut t j * weighted n x S j -
      2*((j:ℚ)+1) * weighted n x S (j+1) := by
  unfold weighted
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [weight_insert ht, show x i * (cut t i * weight S i) * i.choose j =
        x i * weight S i * (cut t i * i.choose j) by ring, cut_choose]
  ring

private theorem weighted_upper {n j : ℕ} {x : ℕ → ℚ} {S : Finset ℕ} {E : ℚ}
    (hS : S ⊆ range n) (hj : j+S.card < n)
    (hm : ∀ u, j ≤ u → u ≤ j+S.card → |moment (range n) x u| ≤ E) :
    |weighted n x S j| ≤ (8*n:ℚ)^S.card * E := by
  induction S using Finset.induction_on generalizing j with
  | empty => simpa [weighted,weight,moment] using hm j le_rfl (by simp)
  | @insert t S ht ih =>
    rw [card_insert_of_notMem ht] at hj hm ⊢
    have hS' : S ⊆ range n := fun i hi => hS (mem_insert_of_mem hi)
    have h0 := ih (j := j) hS' (by omega) (fun i hi hi' => hm i hi (by omega))
    have h1 := ih (j := j+1) hS' (by omega) (fun i hi hi' => hm i (by omega) (by omega))
    have hjn : j < n := by omega
    have hcut := cut_upper (mem_range.mp (hS (mem_insert_self _ _))) hjn
    have hstep : |2*((j:ℚ)+1)| ≤ 4*n := by
      rw [abs_of_nonneg (by positivity)]
      linarith [show (j:ℚ)+1 ≤ n by exact_mod_cast hjn, show (0:ℚ) ≤ n by positivity]
    rw [weighted_step ht]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (4*n:ℚ) * ((8*n:ℚ)^S.card * E) +
          (4*n:ℚ) * ((8*n:ℚ)^S.card * E) :=
        add_le_add (mul_le_mul hcut h0 (abs_nonneg _) (by positivity))
          (mul_le_mul hstep h1 (abs_nonneg _) (by positivity))
      _ = _ := by rw [pow_succ]; ring

private theorem compare_term {S : Finset ℕ} {i j k n : ℕ} {z : ℚ}
    (hS : S ⊆ range n) (hi : i < n) (hj : j ≤ k)
    (hz : 0 ≤ z * weight S i) :
    (8*n : ℚ)^S.card * |z * i.choose k| ≤ 2^(7*n) * (z * weight S i * i.choose j) := by
  have hc : (i.choose k:ℚ) ≤ 2^n * i.choose j := by
    by_cases hki : k ≤ i
    · have hp : 1 ≤ i.choose j := Nat.choose_pos (hj.trans hki)
      exact_mod_cast ((Nat.choose_le_two_pow i k).trans
        ((Nat.pow_le_pow_right (by decide : 0 < 2) hi.le).trans
          (Nat.le_mul_of_pos_right (2^n) hp)))
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    positivity
  rw [abs_mul, abs_of_nonneg (show (0:ℚ) ≤ (i.choose k:ℚ) by positivity)]
  calc
    _ ≤ (2^(6*n) * |weight S i|) * (|z| * (2^n * i.choose j)) :=
      mul_le_mul (weight_lower hS hi)
        (mul_le_mul_of_nonneg_left hc (abs_nonneg _)) (by positivity) (by positivity)
    _ = (2:ℚ)^(6*n+n) * (|z * weight S i| * i.choose j) := by
      rw [pow_add, abs_mul]; ring
    _ = _ := by rw [abs_of_nonneg hz,show 6*n+n=7*n by omega]

/-- Sliding estimate. Only the moments at j through j + card S need
to be controlled. Here the set of cuts S makes the coefficients have
one sign. -/
theorem slide {x : ℕ → ℚ} {S : Finset ℕ} {j k n : ℕ} {E : ℚ}
    (hS : S ⊆ range n) (hs : ∀ i ∈ range n, 0 ≤ x i * weight S i)
    (hj : j+S.card < k) (hk : k < n)
    (hm : ∀ u, j ≤ u → u < k → |moment (range n) x u| ≤ E) :
    |moment (range n) x k| ≤ 2^(7*n) * E := by
  have hn : 0 < n := by omega
  have hup := weighted_upper (x := x) (j := j) hS (hj.trans hk)
    (fun i hi hi' => hm i hi (by omega))
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < (8*n:ℚ)^S.card by positivity)
  calc
    _ ≤ (8*n:ℚ)^S.card * ∑ i ∈ range n, |x i * i.choose k| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ 2^(7*n) * weighted n x S j := by
      unfold weighted
      rw [mul_sum,mul_sum]
      exact sum_le_sum (fun i hi =>
        compare_term hS (mem_range.mp hi) (by omega) (hs i hi))
    _ ≤ 2^(7*n) * ((8*n:ℚ)^S.card * E) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hup) (by positivity)
    _ = _ := by ring

/-- Recover one entry from a window of consecutive moments. -/
theorem bound_entry {x : ℕ → ℚ} {j m n e : ℕ} {E : ℚ}
    (h₁ : ∀ i, i < m → x i = 0)
    (h₂ : ∀ i, m+e ≤ i → x i = 0)
    (hj : j ≤ m) (he : j+e < n) (hm : m < n)
    (hw : ∀ u, j ≤ u → u ≤ j+e → |moment (range n) x u| ≤ E) :
    |x m| ≤ 2^(7*n) * E := by
  obtain ⟨S,hS,hc,hx⟩ := interval_cuts (n:=n) h₁ h₂
  have hup := weighted_upper (x:=x) (j:=j) hS (by omega)
    (fun i hi hi' => hw i hi (by omega))
  have hterm := compare_term hS hm hj (hx m (mem_range.mpr hm))
  rw [Nat.choose_self, Nat.cast_one, mul_one] at hterm
  have hnonneg : ∀ i ∈ range n,
      0 ≤ x i * weight S i * i.choose j := fun i hi =>
    mul_nonneg (hx i hi) (by positivity)
  have hlo : x m * weight S m * m.choose j ≤ weighted n x S j :=
    single_le_sum hnonneg (mem_range.mpr hm)
  have hn : 0 < n := by omega
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < (8*n:ℚ)^S.card by positivity)
  rw [mul_left_comm _ (2^(7*n))]
  exact hterm.trans (mul_le_mul_of_nonneg_left
    (hlo.trans ((le_abs_self _).trans hup)) (by positivity))

end Bounds.Ladder
