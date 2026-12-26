import Bounds.LadderFactor
import Bounds.LadderScale

/-!
# Size of interpolation coefficients

The common correction costs O(n log s) bits. The individual
corrections together cost O(n²/s) bits. They will be enforced by
one pigeonhole argument, amortized over the free coefficients.
-/

namespace Bounds.Ladder
open Finset

private theorem factorial_power (q : ℕ) : q^q ≤ 4^q * q.factorial := by
  apply le_of_mul_le_mul_left _ (Nat.factorial_pos q)
  calc
    _ ≤ q.factorial * (q+1)^q := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.le_succ _) _)
    _ ≤ (q+q).factorial := Nat.factorial_mul_pow_le_factorial
    _ = (q+q).choose q * q.factorial * q.factorial := by
      simpa using (Nat.choose_mul_factorial_mul_factorial (k:=q) (n:=q+q) (by omega)).symm
    _ ≤ (2^(q+q)) * q.factorial * q.factorial :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
    _ = _ := by rw [pow_add, ← mul_pow]; ring

theorem cover_bound (h q : ℕ) : cover h q ≤ (4*h)^(h*q) := by
  apply le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.factorial_pos q) (n:=h))
  rw [cover_eq]
  calc
    _ ≤ (h*q)^(h*q) := Nat.factorial_le_pow _
    _ = h^(h*q)*(q^q)^h := by rw [mul_pow, ← pow_mul, mul_comm q h]
    _ ≤ h^(h*q)*(4^q*q.factorial)^h :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (factorial_power _) _)
    _ = _ := by rw [mul_pow,mul_pow,← pow_mul,mul_comm q h]; ring

private theorem prod_lower (S : Finset ℕ) (hs : ∀ i ∈ S, 0 < i) :
    S.card.factorial ≤ ∏ i ∈ S, i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let i := S.max' h
      have hi : i ∈ S := max'_mem _ _
      have hle : S.card ≤ i := by
        have hsub : S ⊆ Icc 1 i :=
          fun x hx => mem_Icc.mpr ⟨hs x hx,le_max' S x hx⟩
        simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hsub
      have h' := ih (S.erase i) (erase_ssubset hi) (fun j hj => hs j (mem_erase.mp hj).2)
      nth_rw 1 [← card_erase_add_one hi]
      rw [Nat.factorial_succ, ← mul_prod_erase S (fun i => i) hi, card_erase_add_one hi]
      exact Nat.mul_le_mul hle h'
    · simp [not_nonempty_iff_eq_empty.mp h]

private theorem prod_dist (U : Finset ℕ) (i : ℕ)
    (hf : (∀ j ∈ U, j < i) ∨ (∀ j ∈ U, i < j)) :
    U.card.factorial ≤ ∏ j ∈ U, ((i:ℤ)-j).natAbs := by
  let f := fun j : ℕ => ((i:ℤ)-j).natAbs
  have h : Set.InjOn f (↑U : Set ℕ) := by
    intro x hx y hy hxy
    unfold f at hxy
    rcases hf with hf|hf <;> have := hf x hx <;> have := hf y hy <;> omega
  have h' : ∀ j ∈ U.image f, 0 < j := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    unfold f
    rcases hf with hf|hf <;> have := hf x hx <;> omega
  simpa only [card_image_of_injOn h,prod_image h,f] using prod_lower _ h'

theorem lag_bound {U : Finset ℕ} {n i : ℕ} (hU : U ⊆ range n) (hi : i ∈ U) :
    U.card.factorial ≤ 2^(2*n) * (lag U i).natAbs := by
  let L := (U.erase i).filter (fun j => j < i)
  let R := (U.erase i).filter (fun j => ¬ j < i)
  have hL := prod_dist L i (.inl (fun _ hj => (mem_filter.mp hj).2))
  have hR := prod_dist R i (.inr (by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have := (mem_erase.mp hj).1
    omega))
  have h : L.card.factorial * R.card.factorial ≤ (lag U i).natAbs := by
    rw [lag_abs, ← prod_filter_mul_prod_filter_not _ (fun j => j < i)]
    exact Nat.mul_le_mul hL hR
  have hc : L.card + R.card = (U.erase i).card :=
    card_filter_add_card_filter_not (fun j => j < i)
  have hd := (card_le_card hU).trans (card_range n).le
  have he := card_erase_add_one hi
  calc
    _ = U.card * (((U.erase i).card.choose L.card) *
        (L.card.factorial * R.card.factorial)) := by
      have h' := Nat.choose_mul_factorial_mul_factorial (n:=(U.erase i).card)
        (k:=L.card) (by omega)
      rw [show (U.erase i).card-L.card = R.card by omega, mul_assoc] at h'
      rw [h',← he,Nat.factorial_succ]
    _ ≤ 2^n * (2^n * (lag U i).natAbs) := by
      exact Nat.mul_le_mul (hd.trans Nat.lt_two_pow_self.le)
        (Nat.mul_le_mul ((Nat.choose_le_two_pow _ _).trans
          (Nat.pow_le_pow_right (by decide) (by omega))) h)
    _ = _ := by rw [← mul_assoc,← pow_add,two_mul]

theorem cover_small {n s : ℕ} (hn : s^12 ≤ n) :
    cover (s^12) (cutoff n s) ≤ 2^(28*(n*(Nat.log 2 s + 1))) := by
  let w := Nat.log 2 s + 1
  have hw : 1 ≤ w := Nat.succ_pos _
  have hbase : 4*s^12 ≤ 2^(14*w) := by
    have hs' : s ≤ 2^w := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
    calc
      _ ≤ 2^2*(2^w)^12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs' _)
      _ = 2^(2+w*12) := by rw [← pow_mul,← pow_add]
      _ ≤ 2^(14*w) := Nat.pow_le_pow_right (by decide) (by omega)
  refine (cover_bound _ _).trans ((Nat.pow_le_pow_left hbase _).trans ?_)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_left _ (cutoff_upper hn)).trans ?_
  unfold w
  exact le_of_eq (by ring)

theorem adjust_product {U : Finset ℕ} {n s : ℕ}
    (hU : U ⊆ range n) (hs : 22 ≤ s) (hn : n ≤ 2^(s^2))
    (hsize : ((ends U).card+1)^2 * s^24 ≤ n) :
    (∏ i ∈ U, adjust U (cutoff n s) i) < 2^(4*n*(n/s)) := by
  let q := cutoff n s
  have hpos : 0 < s := by omega
  have h₁ : s^24 ≤ n := (Nat.le_mul_of_pos_left _ (by positivity)).trans hsize
  have h₂ : s ≤ s^12 := Nat.le_self_pow (by decide) _
  have h₃ : s^12 ≤ n :=
    (Nat.pow_le_pow_right hpos (by decide : 12 ≤ 24)).trans h₁
  have hq : q ≤ n := by
    have h' := cutoff_upper h₃
    have h'' : 2*q ≤ 2*n := (Nat.mul_le_mul_right _ (by omega : 2 ≤ s^12)).trans h'
    omega
  have hadj (i : ℕ) : adjust U q i ≤
      2^(s^2 * ∑ p ∈ Ico 1 (q+1), excess U p i) := by
    rw [pow_mul,← prod_pow_eq_pow_sum]
    exact prod_le_prod' (fun p hp =>
      Nat.pow_le_pow_left (((Nat.lt_succ_iff.mp (mem_Ico.mp hp).2).trans hq).trans hn) _)
  refine (prod_le_prod' (s:=U) (fun i _ => hadj i)).trans_lt ?_
  rw [prod_pow_eq_pow_sum, ← mul_sum, sum_comm]
  apply Nat.pow_lt_pow_right (by decide)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le s)
  rw [← mul_assoc, ← pow_succ']
  refine (excess_sum hU hs hn hsize).trans_lt ?_
  have he := div_half hpos (h₂.trans h₃)
  have h₄ : n^2 ≤ n * (2*(s*(n/s))) := by
    rw [sq]
    exact Nat.mul_le_mul_left _ he
  have hnpos : 0 < n := by omega
  have hepos : 0 < n/s := Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (hnpos.trans_le he))
  have h₅ : 0 < n * (2*(s*(n/s))) := by positivity
  rw [show s*(4*n*(n/s)) = 2*(n*(2*(s*(n/s)))) by ring]
  omega

end Bounds.Ladder
