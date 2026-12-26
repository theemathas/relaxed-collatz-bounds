import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Linarith

/-! Simultaneous Taylor divisibility at odd integers. One can remove a
linear factor at an approximate root by spending a bounded number
of bits of precision per remaining Taylor coefficient. -/

noncomputable section
namespace Bounds.Entropy.Padic
open Polynomial

variable {x y e : ℤ} {P Q : ℤ[X]} {v c k j : ℕ}

private lemma dvd_pow_iff {a : ℤ} (ha : a ≠ 0) :
    (2:ℤ)^v ∣ a ↔ v ≤ padicValNat 2 a.natAbs := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow]
  exact padicValNat_dvd_iff_le (p := 2) (Int.natAbs_ne_zero.mpr ha)

private lemma strip {a b : ℤ} (ha : a ≠ 0) (hh : a.natAbs ≤ 2^c)
    (h : (2:ℤ)^(v+c) ∣ a*b) : (2:ℤ)^v ∣ b := by
  by_cases hb : b = 0
  · simp [hb]
  have ha' := Int.natAbs_ne_zero.mpr ha
  have hb' := Int.natAbs_ne_zero.mpr hb
  rw [dvd_pow_iff (mul_ne_zero ha hb),Int.natAbs_mul,padicValNat.mul ha' hb'] at h
  have hd : 2^(padicValNat 2 a.natAbs) ∣ a.natAbs :=
    (padicValNat_dvd_iff_le ha').mpr le_rfl
  have : padicValNat 2 a.natAbs ≤ c :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hd).trans hh)
  rw [dvd_pow_iff hb]
  omega

private lemma taylor_subst (h : P = (X-C y)*Q+C e) :
    taylor x P = X*(taylor x Q)+C (x-y)*(taylor x Q)+C e := by
  rw [h, map_add,taylor_mul,map_sub,taylor_X,taylor_C,taylor_C,map_sub]
  ring

private lemma jet_zero (h : P = (X-C y)*Q+C e) :
    (taylor x P).coeff 0 = (x-y)*(taylor x Q).coeff 0 + e := by
  rw [taylor_subst h,coeff_add,coeff_add,coeff_X_mul_zero,coeff_C_mul,coeff_C_zero,zero_add]

private lemma jet_succ (h : P = (X-C y)*Q+C e) :
    (taylor x P).coeff (j+1) = (taylor x Q).coeff j + (x-y)*(taylor x Q).coeff (j+1) := by
  rw [taylor_subst h,coeff_add,coeff_add,coeff_X_mul,coeff_C_mul,coeff_C,if_neg (by omega),add_zero]

private lemma strip_jet (h : P = (X-C y)*Q+C e) (hne : x ≠ y)
    (hxy : (x-y).natAbs ≤ 2^c)
    (he : (2:ℤ)^(v+c*(k+1)) ∣ e)
    (hj : j ≤ k)
    (hp : ∀ i ≤ j, (2:ℤ)^(v+c*(k+1-i)) ∣ (taylor x P).coeff i) :
    (2:ℤ)^(v+c*(k-j)) ∣ (taylor x Q).coeff j := by
  induction j with
  | zero =>
    apply strip (sub_ne_zero.mpr hne) hxy
    have h₀ := hp 0 le_rfl
    rw [jet_zero h] at h₀
    rw [Nat.sub_zero,add_assoc,← Nat.mul_succ]
    exact (dvd_add_left he).mp h₀
  | succ j ih =>
    have hh := ih (by omega) (fun i hi => hp i (by omega))
    have hs := hp _ le_rfl
    rw [jet_succ h, Nat.succ_sub_succ_eq_sub] at hs
    apply strip (sub_ne_zero.mpr hne) hxy
    rw [add_assoc,← Nat.mul_succ,show (k-(j+1)).succ = k-j by omega]
    exact (dvd_add_right hh).mp hs

private lemma weaker {x : ℤ} {n m : ℕ} (h : n ≤ m)
    (hd : (2:ℤ)^m ∣ x) : (2:ℤ)^n ∣ x := (pow_dvd_pow _ h).trans hd

private lemma restore (h : P = (X-C y)*Q+C e)
    (he : (2:ℤ)^(k+1) ∣ e) (hxy : 2 ∣ x-y)
    (hq : ∀ i, (2:ℤ)^(k-i) ∣ (taylor x Q).coeff i) :
    (2:ℤ)^(k+1-j) ∣ (taylor x P).coeff j := by
  cases j with
  | zero =>
    rw [jet_zero h]
    apply dvd_add _ he
    rw [pow_succ']
    exact mul_dvd_mul hxy (hq 0)
  | succ j =>
    rw [jet_succ h,Nat.succ_sub_succ_eq_sub]
    apply dvd_add (hq j)
    apply weaker (show k-j ≤ (k-(j+1))+1 by omega)
    rw [pow_succ']
    exact mul_dvd_mul hxy (hq _)

private lemma interpolate (s : Multiset ℤ) (hv : s.card ≤ v)
    (hsmall : ∀ a ∈ s, ∀ b ∈ s, (a-b).natAbs ≤ 2^c)
    (heven : ∀ y ∈ s, 2 ∣ x-y)
    (hp : ∀ z ∈ s, ∀ i < s.count z,
      (2:ℤ)^(v+c*(s.card-i)) ∣ (taylor z P).coeff i) :
    ∀ j, (2:ℤ)^(s.card-j) ∣ (taylor x P).coeff j := by
  induction s using Multiset.induction_on generalizing P with
  | empty => simp
  | @cons y s ih =>
    have he := hp y (Multiset.mem_cons_self _ _) 0 (by simp)
    rw [taylor_coeff_zero,Multiset.card_cons,Nat.sub_zero] at he
    rw [Multiset.card_cons] at hv ⊢
    obtain ⟨Q,hQ⟩ := X_sub_C_dvd_sub_C_eval (p := P) (a := y)
    have h := sub_eq_iff_eq_add.mp hQ
    intro j
    apply restore h (weaker (by omega) he) (heven _ (Multiset.mem_cons_self _ _))
    have hmem (z : ℤ) (hz : z ∈ s) : z ∈ y ::ₘ s := Multiset.mem_cons_of_mem hz
    apply ih (by omega) (fun a ha b hb => hsmall a (hmem _ ha) b (hmem _ hb))
      (fun z hz => heven z (hmem _ hz))
    intro z hz i hi
    rcases eq_or_ne z y with rfl|hne
    · have ht := hp _ (Multiset.mem_cons_self _ _) (i+1) (by simpa)
      rwa [jet_succ h,sub_self,zero_mul,add_zero,Multiset.card_cons,
        Nat.succ_sub_succ_eq_sub] at ht
    · have hk : i ≤ s.card := hi.le.trans (Multiset.count_le_card _ _)
      apply strip_jet h hne (hsmall _ (hmem _ hz) _ (Multiset.mem_cons_self _ _)) he hk
      intro r hr
      simpa only [Multiset.card_cons] using hp z (hmem _ hz) r
        (by simp [hne]; omega)

/-- Interpolation on a multiset of odd integers. For the output one
can use any odd integer, including a higher jet at a source node. -/
theorem jet_bound (s : Multiset ℤ)
    (hsmall : ∀ a ∈ s, ∀ b ∈ s, (a-b).natAbs ≤ 2^c)
    (heven : ∀ y ∈ s, 2 ∣ x-y)
    (hp : ∀ z ∈ s, ∀ i < s.count z,
      (2:ℤ)^(s.card+c*s.card) ∣ (taylor z P).coeff i) (j : ℕ) :
    (2:ℤ)^(s.card-j) ∣ (taylor x P).coeff j := by
  apply interpolate s le_rfl hsmall heven _ j
  intro z hz i hi
  exact weaker (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _) (hp z hz i hi)

end Bounds.Entropy.Padic
