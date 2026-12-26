import Bounds.LadderExcess
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Int.NatAbs

/-!
# Simultaneous denominators with small individual remainders

For a node i, the product of its differences from the other nodes
divides a common large factor times an individual remainder. Small
prime powers are accounted for by a factorial plus the excesses at
this node. Larger prime powers fit into a multinomial coefficient.
-/

namespace Bounds.Ladder
open Finset

/-- Signed Lagrange denominator. -/
def lag (U : Finset ℕ) (i : ℕ) : ℤ := ∏ y ∈ U.erase i, ((i:ℤ)-y)

/-- Individual correction factor up to cutoff q. -/
def adjust (U : Finset ℕ) (q i : ℕ) : ℕ :=
  ∏ p ∈ Ico 1 (q+1), p^(excess U p i)

/-- Common factor for the contribution from moduli larger than q. -/
def cover (h q : ℕ) : ℕ := Nat.multinomial (range h) (fun _ => q)

theorem cover_eq (h q : ℕ) :
    q.factorial ^ h * cover h q = (h*q).factorial := by
  simpa [cover, nsmul_eq_mul] using Nat.multinomial_spec (range h) (fun _ => q)

theorem cover_pos (h q : ℕ) : 0 < cover h q :=
  Nat.pos_of_mul_pos_left ((Nat.factorial_pos _).trans_eq (cover_eq h q).symm)

theorem lag_nonzero (U : Finset ℕ) (i : ℕ) : lag U i ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro y hy
  have := (mem_erase.mp hy).1
  omega

theorem lag_abs (U : Finset ℕ) (i : ℕ) :
    (lag U i).natAbs = ∏ y ∈ U.erase i, ((i:ℤ)-y).natAbs :=
  map_prod Int.natAbsHom (fun y : ℕ => (i:ℤ)-y) (U.erase i)

theorem adjust_pos (U : Finset ℕ) (q i : ℕ) : 0 < adjust U q i :=
  prod_pos (fun _ hp => Nat.pow_pos (mem_Ico.mp hp).1)

private theorem lag_order {U : Finset ℕ} {i n p b : ℕ} (hU : U ⊆ range n)
    (hi : i ∈ U) (hp : p.Prime) (hb : n ≤ b) :
    (lag U i).natAbs.factorization p =
      ∑ k ∈ Ico 1 b, (res U (p^k) (i%(p^k)) - 1) := by
  have hpos (y : ℕ) (hy : y ∈ U.erase i) : 0 < ((i:ℤ)-y).natAbs := by
    have := (mem_erase.mp hy).1
    omega
  rw [lag_abs, Nat.factorization_prod_apply (fun y hy => (hpos y hy).ne')]
  have h (y : ℕ) (hy : y ∈ U.erase i) :
      ((i:ℤ)-y).natAbs.factorization p =
        ∑ k ∈ Ico 1 b, if y%(p^k) = i%(p^k) then 1 else 0 := by
    have hy' := mem_range.mp (hU (mem_erase.mp hy).2)
    have hi' := mem_range.mp (hU hi)
    have hb' : b < p^b := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left hp.two_le b)
    have hdiff : ((i:ℤ)-y).natAbs < p^b := by omega
    rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (hpos y hy) hdiff,
      sum_boole,Nat.cast_id]
    congr 1
    apply filter_congr
    intro k _
    change p^k ∣ ((i:ℤ)-y).natAbs ↔ y ≡ i [MOD p^k]
    rw [Nat.modEq_iff_dvd,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl (fun k _ => ?_)
  unfold res
  rw [sum_boole,Nat.cast_id,filter_erase,card_erase_of_mem]
  exact mem_filter.mpr ⟨hi,rfl⟩

private theorem adjust_order (U : Finset ℕ) {p : ℕ} (hp : p.Prime) (q i b : ℕ) :
    (∑ k ∈ Ico 1 b, if p^k ≤ q then excess U (p^k) i else 0) ≤
      (adjust U q i).factorization p := by
  let S := (Ico 1 b).filter (fun k => p^k ≤ q)
  have hI : S.image (fun k => p^k) ⊆ Ico 1 (q+1) := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    exact mem_Ico.mpr ⟨Nat.pow_pos hp.pos,Nat.lt_succ_of_le (mem_filter.mp hk).2⟩
  have inj : Set.InjOn (fun k => p^k) (↑S : Set ℕ) :=
    (pow_right_strictMono₀ hp.one_lt).injective.injOn
  unfold adjust
  rw [← sum_filter, Nat.factorization_prod_apply (fun t ht =>
    (Nat.pow_pos (mem_Ico.mp ht).1).ne')]
  refine le_trans ?_ (sum_le_sum_of_subset hI)
  rw [sum_image inj]
  apply sum_le_sum
  intro k hk
  have h₁ := (mem_Ico.mp (mem_filter.mp hk).1).1
  rw [Nat.factorization_pow, hp.factorization_pow,Finsupp.smul_apply,
    Finsupp.single_eq_same,nsmul_eq_mul,Nat.cast_id]
  exact Nat.le_mul_of_pos_right _ h₁

private theorem modulus_le {U : Finset ℕ} {n h q : ℕ}
    (hU : U ⊆ range n) (hn : n ≤ h*q) (i : ℕ) {p : ℕ} (hp : 0 < p) :
    (res U p (i%p) - 1) + h*(q/p) ≤
      U.card/p + (h*q)/p + (if p ≤ q then excess U p i else 0) := by
  split
  · unfold excess
    rw [Nat.add_right_comm (U.card/p)]
    have sub (x y : ℕ) : x ≤ y + (x-y) := by omega
    exact Nat.add_le_add (sub _ _) (Nat.mul_div_le_mul_div_assoc h q p)
  · have hz : q/p = 0 := Nat.div_eq_of_lt (by omega)
    rw [hz,mul_zero]
    have hr := res_interval hU p (i%p)
    have h₁ : res U p (i%p) - 1 ≤ h*q/p := by
      apply (Nat.le_div_iff_mul_le hp).mpr
      rw [mul_comm, Nat.mul_sub, mul_one]
      omega
    simpa using h₁.trans (Nat.le_add_left (h*q/p) (U.card/p))

theorem lag_dvd {U : Finset ℕ} {n h q i : ℕ}
    (hU : U ⊆ range n) (hi : i ∈ U) (hn : n ≤ h*q) :
    (lag U i).natAbs ∣ U.card.factorial * cover h q * adjust U q i := by
  apply Nat.dvd_of_mul_dvd_mul_left (k:=q.factorial^h)
    (Nat.pow_pos (Nat.factorial_pos _))
  rw [show q.factorial^h * (U.card.factorial * cover h q * adjust U q i) =
    U.card.factorial * (h*q).factorial * adjust U q i by rw [← cover_eq]; ring,
    Nat.mul_comm (q.factorial^h)]
  have hl : (lag U i).natAbs ≠ 0 := by have := lag_nonzero U i; omega
  have ha := (adjust_pos U q i).ne'
  have hf := Nat.factorial_ne_zero q
  have hd := Nat.factorial_ne_zero U.card
  have hh := Nat.factorial_ne_zero (h*q)
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero hl (pow_ne_zero _ hf))
    (mul_ne_zero (mul_ne_zero hd hh) ha)).mp
  intro p
  by_cases hp : p.Prime
  · let b := h*q+q+1
    have h₁ : Nat.log p q < b := by have := Nat.log_le_self p q; unfold b; omega
    have h₂ : Nat.log p (h*q) < b := by
      have := Nat.log_le_self p (h*q)
      unfold b
      omega
    have h₃ : Nat.log p U.card < b := by
      have := Nat.log_le_self p U.card
      have := (card_le_card hU).trans (card_range n).le
      unfold b
      omega
    rw [Nat.factorization_mul hl (pow_ne_zero _ hf),
      Nat.factorization_mul (mul_ne_zero hd hh) ha, Nat.factorization_mul hd hh,
      Nat.factorization_pow,Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,
      Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id,lag_order hU hi hp (b:=b) (by unfold b; omega),
      Nat.factorization_factorial hp h₁,Nat.factorization_factorial hp h₂,
      Nat.factorization_factorial hp h₃,mul_sum]
    refine le_trans ?_ (Nat.add_le_add_left (adjust_order U hp q i b) _)
    rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum (fun _ _ => modulus_le hU hn i (Nat.pow_pos hp.pos))
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end Bounds.Ladder
