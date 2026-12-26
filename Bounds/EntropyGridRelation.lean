import Bounds.EntropyPrune

/-! A short integer relation among near-geometric integers.
The key is to pigeonhole the small jumps, then use divisibility to
make the resulting homogeneous recurrence vanish at zero. -/

namespace Bounds.Entropy.Grid
open Finset

variable {R A X h v t d : ℕ} {W : ℕ → ℤ} {r T : ℚ}

lemma sum_bound {a : Fin (d+1) → ℤ} (ha : ∀ i, (a i).natAbs ≤ 2^A)
    (hd : d+1 ≤ 2^R) {w : Fin (d+1) → ℚ} (hw : ∀ i, |w i| ≤ 2^h) :
    |∑ i, (a i:ℚ)*w i| ≤ 2^(R+A+h) := by
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ : Fin (d+1), (2:ℚ)^A*2^h := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,← Int.cast_abs,← Int.natCast_natAbs]
      exact mul_le_mul (by exact_mod_cast ha i) (hw i) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_add,pow_add,
        mul_assoc ((2:ℚ)^R)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)

private lemma jump_bound (hr : r = (3:ℚ)^t/2^v) (hr₀ : 1 ≤ r) (hr₁ : r ≤ 3)
    (hw : ∀ i ≤ 2*d, |(2:ℚ)^v*W i - T*r^i| ≤ 2^h)
    (j : ℕ) (hj : j < 2*d) :
    ((2:ℤ)^v*W (j+1)-3^t*W j).natAbs ≤ 2^(h+2) := by
  have hr' : r*2^v = 3^t := by rw [hr,div_mul_cancel₀ _ (by positivity)]
  have he : (2:ℚ)^v*W (j+1)-3^t*W j =
      (2^v*W (j+1)-T*r^(j+1))-r*(2^v*W j-T*r^j) := by
    rw [← hr',pow_succ]; ring
  have hb : |(2:ℚ)^v*W (j+1)-3^t*W j| ≤ 2^(h+2) := by
    rw [he]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans hr₀)]
    refine (add_le_add (hw _ hj) (mul_le_mul hr₁ (hw j hj.le)
      (abs_nonneg _) (by norm_num))).trans ?_
    rw [pow_add]
    linarith
  have hb' : |(2:ℤ)^v*W (j+1)-3^t*W j| ≤ 2^(h+2) := by exact_mod_cast hb
  rw [← Int.natCast_natAbs] at hb'
  exact_mod_cast hb'

private lemma count (hd : d+1 ≤ 2^R) (hA : A = (h+R+5)*d+1) :
    (2*((d+1)*(2^A*2^(h+2)))+1)^d < (2^A)^(d+1) := by
  have hb : 2*((d+1)*(2^A*2^(h+2)))+1 ≤ 2^(A+(h+R+5)) := by
    have hu := Nat.mul_le_mul_right (2^A*2^(h+2)) hd
    rw [← pow_add,← pow_add] at hu
    have hp : 0 < 2^(R+(A+(h+2))) := by positivity
    rw [show A+(h+R+5) = R+(A+(h+2))+3 by omega,pow_add _ _ 3]
    rw [← pow_add]
    norm_num
    omega
  refine (Nat.pow_le_pow_left hb d).trans_lt ?_
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by nlinarith only [hA])

private def row (a : Fin (d+1) → ℤ) (Y : Fin (d+1) → ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ i, a i * Y i j

private lemma row_divides {p q : ℕ → ℕ} {Y : Fin (d+1) → ℕ → ℤ}
    (a : Fin (d+1) → ℤ)
    (he : ∀ j : Fin d, (∑ i, a i *
      ((2:ℤ)^q (j.val+1)*Y i (j.val+1)-3^p j.val*Y i j.val)) = 0) :
    (2:ℤ)^(∑ j ∈ range d, q (j+1)) ∣ row a Y 0 := by
  have hs (j : ℕ) (hj : j < d) : 3^p j*row a Y j = 2^q (j+1)*row a Y (j+1) := by
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [row,row,mul_sum,mul_sum,← sum_sub_distrib]
    refine Eq.trans (sum_congr rfl ?_) (he ⟨j,hj⟩)
    intro i _
    dsimp only
    ring
  have h (j : ℕ) (hj : j ≤ d) :
      (3:ℤ)^(∑ l ∈ range j, p l)*row a Y 0 =
        (2:ℤ)^(∑ l ∈ range j, q (l+1))*row a Y j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ,sum_range_succ,add_comm _ (p j),pow_add,pow_add (2:ℤ),
        mul_assoc,ih (by omega),mul_left_comm,hs j hj,mul_assoc]
  have hc : IsCoprime (2:ℤ) 3 := ⟨-1,1,by decide⟩
  apply (hc.pow (n:=∑ l ∈ range d, p l)).dvd_of_dvd_mul_left
  rw [h _ le_rfl]
  exact dvd_mul_right _ _

/-- The powers of 3 and denominator exponents may vary from row
to row. The total denominator supplies the contradiction. -/
theorem mixed_relation {p q : ℕ → ℕ} {Y : Fin (d+1) → ℕ → ℤ} {B : ℕ}
    (hY : ∀ i, |(2:ℚ)^q 0 * Y i 0| ≤ 2^B)
    (hF : ∀ i, ∀ j : Fin d, ((2:ℤ)^q (j.val+1)*Y i (j.val+1)-
      3^p j.val*Y i j.val).natAbs ≤ 2^(h+2))
    (hd : d+1 ≤ 2^R) (hA : A = (h+R+5)*d+1)
    (hu : R+A+B < q 0 + ∑ j ∈ range d, q (j+1)) :
    ∃ a : Fin (d+1) → ℤ, (∃ i, a i ≠ 0) ∧ (∀ i, (a i).natAbs ≤ 2^A) ∧
      (∑ i, a i * Y i 0) = 0 := by
  let F (i : Fin (d+1)) (j : Fin d) :=
    (2:ℤ)^q (j.val+1)*Y i (j.val+1)-3^p j.val*Y i j.val
  obtain ⟨a,ha,hb,he,_⟩ := short_slice (R:=0) (A:=2^A) F hF
    (fun _ => 0) (by simp) (by simp) (by simpa using count hd hA)
  refine ⟨a,ha,hb,?_⟩
  have hf : (2:ℤ)^(q 0 + ∑ j ∈ range d, q (j+1)) ∣ (2:ℤ)^q 0 * row a Y 0 := by
    rw [pow_add]
    exact mul_dvd_mul_left _ (row_divides a he)
  have hc : |(2:ℚ)^q 0 * (row a Y 0:ℚ)| ≤ 2^(R+A+B) := by
    rw [row,Int.cast_sum,mul_sum]
    simp only [Int.cast_mul,mul_left_comm ((2:ℚ)^q 0)]
    exact sum_bound hb hd hY
  have hg : |(2:ℤ)^q 0 * row a Y 0| < (2:ℤ)^(q 0 + ∑ j ∈ range d, q (j+1)) := by
    exact_mod_cast hc.trans_lt (pow_lt_pow_right₀ (by norm_num : (1:ℚ) < 2) hu)
  change row a Y 0 = 0
  by_contra hn
  rw [← Int.natAbs_dvd_natAbs] at hf
  have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero
    (by positivity : (2:ℤ)^q 0 ≠ 0) hn)) hf
  rw [Int.natAbs_pow] at hh
  rw [← Int.natCast_natAbs] at hg
  exact hg.not_ge (by exact_mod_cast hh)

private lemma word_size (hr₀ : 1 ≤ r) (hr₁ : r ≤ 3)
    (ht : |T| ≤ 2^(X+h))
    (hw : ∀ i ≤ 2*d, |(2:ℚ)^v*W i - T*r^i| ≤ 2^h)
    (i : Fin (d+1)) :
    |(2:ℚ)^v * W i.val| ≤ 2^(X+h+2*d+1) := by
  have hr : |r^i.val| ≤ 2^(2*d) := by
    rw [abs_pow,abs_of_nonneg (zero_le_one.trans hr₀),pow_mul]
    exact (pow_le_pow_left₀ (zero_le_one.trans hr₀)
      (hr₁.trans (by norm_num : (3:ℚ) ≤ 2^2)) _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hz := abs_add_le ((2:ℚ)^v * W i.val - T*r^i.val) (T*r^i.val)
  rw [sub_add_cancel] at hz
  refine hz.trans ?_
  rw [abs_mul T,pow_succ,mul_two]
  refine add_le_add ((hw _ (by omega)).trans (pow_le_pow_right₀ (by norm_num)
    (by omega))) ?_
  rw [pow_add]
  exact mul_le_mul ht hr (abs_nonneg _) (by positivity)

theorem relation (hr : r = (3:ℚ)^t/2^v) (hr₀ : 1 ≤ r) (hr₁ : r ≤ 3)
    (ht : |T| ≤ 2^(X+h))
    (hw : ∀ i ≤ 2*d, |(2:ℚ)^v*W i - T*r^i| ≤ 2^h)
    (hd : d+1 ≤ 2^R) (hA : A = (h+R+5)*d+1)
    (hu : X+(R+A+h+2*d+1) < v*(d+1)) :
    ∃ a : Fin (d+1) → ℤ, (∃ i, a i ≠ 0) ∧ (∀ i, (a i).natAbs ≤ 2^A) ∧
      (∑ i, a i * W i.val) = 0 := by
  have hY (i : Fin (d+1)) : |(2:ℚ)^v * W (i.val+0)| ≤ 2^(X+h+2*d+1) :=
    word_size hr₀ hr₁ ht hw i
  have hF (i : Fin (d+1)) (j : Fin d) :
      ((2:ℤ)^v * W (i.val+(j.val+1))-3^t * W (i.val+j.val)).natAbs ≤ 2^(h+2) := by
    rw [← add_assoc]
    exact jump_bound hr hr₀ hr₁ hw _ (by omega)
  apply mixed_relation (Y:=fun i j => W (i.val+j)) (p:=fun _ => t) (q:=fun _ => v)
    hY hF hd hA
  rw [sum_const,card_range,smul_eq_mul,Nat.mul_comm d]
  rw [Nat.mul_succ] at hu
  omega

end Bounds.Entropy.Grid
