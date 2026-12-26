import Bounds.LadderPolynomial

/-!
# Harmonic estimates for counting congruent pairs

All sums have rational values. The main estimate compares two
discretizations of the same multiplicative interval by subdividing
unit intervals on both sides.
-/

namespace Bounds.Ladder
open Finset

def harmonic (a b : ℕ) : ℚ := ∑ i ∈ Ico a b, 1/(i:ℚ)

theorem harmonic_nonneg (a b : ℕ) : 0 ≤ harmonic a b :=
  sum_nonneg (fun _ _ => by positivity)

theorem harmonic_mono {a b c d : ℕ} (ha : c ≤ a) (hb : b ≤ d) :
    harmonic a b ≤ harmonic c d :=
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico ha hb) (fun _ _ _ => by positivity)

private theorem harmonic_block {a b c : ℕ} (hab : a ≤ b) :
    harmonic (c*a) (c*b) = ∑ p ∈ Ico a b, harmonic (c*p) (c*(p+1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp [harmonic]
  | succ b hb ih =>
    rw [sum_Ico_succ_top hb, ← ih]
    exact (sum_Ico_consecutive _ (Nat.mul_le_mul_left c hb)
      (Nat.mul_le_mul_left c (by omega))).symm

private theorem harmonic_unit {a c : ℕ} (ha : 0 < a) (hc : 0 < c) :
    1/((a:ℚ)+1) ≤ harmonic (c*a) (c*(a+1)) ∧ harmonic (c*a) (c*(a+1)) ≤ 1/(a:ℚ) := by
  have block (j : ℕ) (hj : 0 < j) :
      (∑ _i ∈ Ico (c*a) (c*(a+1)), 1/((c*j:ℕ):ℚ)) = 1/(j:ℚ) := by
    rw [sum_const, Nat.card_Ico, Nat.mul_succ, Nat.add_sub_cancel_left, nsmul_eq_mul]
    push_cast
    field_simp
  constructor
  · rw [← Nat.cast_succ, ← block (a+1) (by omega)]
    exact sum_le_sum (fun i hi => one_div_le_one_div_of_le
      (by have := (Nat.mul_pos hc ha).trans_le (mem_Ico.mp hi).1; positivity)
      (by exact_mod_cast (mem_Ico.mp hi).2.le))
  · rw [← block a ha]
    exact sum_le_sum (fun i hi => one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (mem_Ico.mp hi).1))

/-- Dyadic upper bound on a harmonic sum. -/
theorem harmonic_le {n b : ℕ} (hn : n ≤ 2^b) :
    harmonic 1 (n+1) ≤ (b:ℚ)+1 := by
  suffices hh : harmonic 1 (2^b+1) ≤ (b:ℚ)+1 by
    exact (harmonic_mono le_rfl (by omega)).trans hh
  clear hn
  induction b with
  | zero =>
    norm_num [harmonic, sum_Ico_eq_sum_range]
  | succ b ih =>
    have hp : 0 < 2^b := by positivity
    have hb : harmonic (2^b+1) (2^(b+1)+1) ≤ 1 := by
      refine le_trans ?_ ((harmonic_unit (a:=1) (c:=2^b) (by decide) hp).2.trans
        (by norm_num))
      rw [pow_succ, Nat.mul_one]
      unfold harmonic
      rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range,
        show 2^b*2+1-(2^b+1) = 2^b*2 - 2^b by omega]
      apply sum_le_sum
      intro i _
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show
        2^b+i ≤ 2^b+1+i by omega))
    have he : harmonic 1 (2^b+1) + harmonic (2^b+1) (2^(b+1)+1) =
        harmonic 1 (2^(b+1)+1) :=
      sum_Ico_consecutive _ (by omega) (by rw [pow_succ]; omega)
    rw [← he, Nat.cast_succ]
    exact add_le_add ih hb

/-- Subdivide [a,b) and compare with a dilation of the other interval. -/
theorem harmonic_kernel {a b t : ℕ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) :
    harmonic (t/b+1) (t/a+1) ≤ harmonic a b + (b:ℚ)/t := by
  let l := t/b+1
  let u := t/a
  have hl : 0 < l := Nat.succ_pos _
  have hlt : t < b*l := Nat.lt_mul_div_succ _ (by omega : 0 < b)
  have hsmall : 1/(l:ℚ) ≤ (b:ℚ)/t := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hlt.le
  by_cases hlu : l ≤ u
  · have hcross : a*u ≤ b*l := (Nat.mul_div_le t a).trans hlt.le
    have hs : harmonic (l+1) (u+1) ≤ harmonic (a*l) (a*u) := by
      rw [harmonic_block hlu]
      unfold harmonic
      rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range,
        show u+1-(l+1)=u-l by omega]
      apply sum_le_sum
      intro i _
      rw [show l+1+i = l+i+1 by omega, Nat.cast_succ]
      exact (harmonic_unit (a:=l+i) (by omega) ha).1
    have hs' : harmonic (a*l) (b*l) ≤ harmonic a b := by
      rw [Nat.mul_comm a, Nat.mul_comm b, harmonic_block hab]
      exact sum_le_sum (fun i hi => (harmonic_unit (ha.trans_le (mem_Ico.mp hi).1) hl).2)
    have he : harmonic l (l+1) + harmonic (l+1) (u+1) = harmonic l (u+1) :=
      sum_Ico_consecutive _ (by omega) (by omega)
    have h1 : harmonic l (l+1) = 1/(l:ℚ) := by simp [harmonic]
    change harmonic l (u+1) ≤ _
    rw [← he, h1, add_comm]
    exact add_le_add (hs.trans ((harmonic_mono le_rfl hcross).trans hs')) hsmall
  · change harmonic l (u+1) ≤ _
    have : Ico l (u+1) = ∅ := Ico_eq_empty_of_le (by omega)
    rw [harmonic, this, sum_empty]
    exact add_nonneg (harmonic_nonneg _ _) (by positivity)

end Bounds.Ladder
