import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith

/-! A common denominator for integrating polynomials. The two binomial
coefficients below supply every prime-power factor needed to pass from
a block of length n to one of length 6n. -/

namespace Bounds.Entropy.Logs
open Finset

variable {k n q p D : ℕ}

private lemma carry (hq : n < q) (h : q ≤ 6*n) :
    q ≤ 3*n%q + 3*n%q ∨ q ≤ n%q + 2*n%q := by
  rw [Nat.mod_eq_of_lt hq]
  by_cases h₀ : 3*n < q
  · left
    rw [Nat.mod_eq_of_lt h₀]
    omega
  by_cases h₁ : 2*n < q
  · right
    rw [Nat.mod_eq_of_lt h₁]
    omega
  by_cases h₂ : 3*n < 2*q
  · left
    rw [Nat.mod_eq_sub_mod (show q ≤ 3*n by omega),
      Nat.mod_eq_of_lt (show 3*n-q < q by omega)]
    omega
  right
  rw [Nat.mod_eq_sub_mod (show q ≤ 2*n by omega),
    Nat.mod_eq_of_lt (show 2*n-q < q by omega)]
  omega

private def block (n : ℕ) := (6*n).choose (3*n) * (3*n).choose n

private lemma block_pos (n : ℕ) : 0 < block n :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

private lemma block_lower (hp : p.Prime) (hn : 0 < n) :
    Nat.log p (6*n) ≤ Nat.log p n + (block n).factorization p := by
  let B := Nat.log p (6*n)+1
  have h₁ : Nat.log p (6*n) < B := Nat.lt_succ_self _
  have h₂ : Nat.log p (3*n) < B :=
    (Nat.log_mono_right (show 3*n ≤ 6*n by omega)).trans_lt h₁
  rw [block,Nat.factorization_mul (Nat.choose_pos (by omega)).ne'
    (Nat.choose_pos (by omega)).ne',Finsupp.add_apply,
    Nat.factorization_choose hp (by omega) h₁,Nat.factorization_choose hp (by omega) h₂,
    show 6*n-3*n=3*n by omega,show 3*n-n=2*n by omega]
  apply Nat.sub_le_iff_le_add'.mp
  have h : Nat.log p (6*n) - Nat.log p n = (Ico (Nat.log p n+1) B).card := by
    rw [Nat.card_Ico]
    unfold B
    omega
  rw [h]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  obtain ⟨hil,hih⟩ := mem_Ico.mp hi
  have ht : i ∈ Ico 1 B := mem_Ico.mpr ⟨by omega,hih⟩
  have hlow : n < p^i :=
    (Nat.lt_pow_succ_log_self hp.one_lt n).trans_le
      (Nat.pow_le_pow_right hp.pos hil)
  have hhigh : p^i ≤ 6*n := Nat.pow_le_of_le_log (by omega) (Nat.le_of_lt_succ hih)
  rcases carry hlow hhigh with hl|hr
  · exact mem_union_left _ (mem_filter.mpr ⟨ht,hl⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨ht,hr⟩)


private lemma combine (hn : 0 < n) (hD : 0 < D)
    (h : ∀ j, 0 < j → j ≤ n → j ∣ D) (hk : 0 < k) (hk' : k ≤ 6*n) :
    k ∣ D * block n := by
  apply (Nat.factorization_le_iff_dvd hk.ne' (Nat.mul_pos hD (block_pos n)).ne').mp
  intro p
  by_cases hp : p.Prime
  swap
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _
  have h₀ : k.factorization p ≤ Nat.log p (6*n) := by
    have hq := (hp.pow_dvd_iff_le_factorization hk.ne').mpr (le_refl (k.factorization p))
    exact Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd hk hq).trans hk')
  have h₁ : Nat.log p n ≤ D.factorization p :=
    (hp.pow_dvd_iff_le_factorization hD.ne').mp
      (h _ (pow_pos hp.pos _) (Nat.pow_log_le_self _ hn.ne'))
  rw [Nat.factorization_mul hD.ne' (block_pos _).ne',Finsupp.add_apply]
  exact h₀.trans ((block_lower hp hn).trans (Nat.add_le_add_right h₁ _))

theorem denominator (n : ℕ) :
    ∃ D : ℕ, 0 < D ∧ (∀ j, 0 < j → j ≤ n → j ∣ D) ∧ D^11 ≤ 2^(20*n+66000) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 600
    · refine ⟨n.factorial,Nat.factorial_pos _,fun _ => Nat.dvd_factorial,?_⟩
      have h₀ : n ≤ 2^10 := by omega
      have h' := (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left h₀ n)
      refine (Nat.pow_le_pow_left h' 11).trans ?_
      rw [←pow_mul,←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    let m := (n+5)/6
    obtain ⟨D,hD,h,hb⟩ := ih m (by unfold m; omega)
    refine ⟨D*block m,Nat.mul_pos hD (block_pos _),
      fun j hj hr => combine (by unfold m; omega) hD h hj (by unfold m; omega),?_⟩
    have h₀ : block m ≤ 2^(9*m) := by
      rw [block,show 9*m=6*m+3*m by omega,pow_add]
      exact Nat.mul_le_mul (Nat.choose_le_two_pow ..) (Nat.choose_le_two_pow ..)
    rw [mul_pow]
    refine (Nat.mul_le_mul hb (Nat.pow_le_pow_left h₀ 11)).trans ?_
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold m; omega)

theorem scaled_denominator (m : ℕ) :
    ∃ D : ℕ, 0 < D ∧ (∀ j, 0 < j → j ≤ 7*(11*m) → j ∣ D) ∧ D ≤ 2^(140*m+6000) := by
  obtain ⟨D,hD,hd,hb⟩ := denominator (7*(11*m))
  refine ⟨D,hD,hd,?_⟩
  by_contra! hn
  have h := Nat.pow_lt_pow_left hn (by decide : (11:ℕ) ≠ 0)
  rw [←pow_mul,show (140*m+6000)*11 = 20*(7*(11*m))+66000 by omega] at h
  exact h.not_ge hb

end Bounds.Entropy.Logs
