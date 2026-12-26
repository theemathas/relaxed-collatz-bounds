import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Linarith

/-! Simultaneous Taylor divisibility at odd integers. Remove each
linear factor at a node with maximal remaining interpolation cost.
For a multiset of geometric nodes the total loss is then linear in
the number of nodes including repetitions. -/

noncomputable section
namespace Bounds.Entropy.Padic
open Polynomial

variable {x y e : ℤ} {P Q : ℤ[X]} {v c k j : ℕ}

private lemma dvd_pow_iff {a : ℤ} (ha : a ≠ 0) :
    (2:ℤ)^v ∣ a ↔ v ≤ padicValNat 2 a.natAbs := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow]
  exact padicValNat_dvd_iff_le (p := 2) (Int.natAbs_ne_zero.mpr ha)

lemma val_le {a : ℤ} (ha : a ≠ 0) (hh : a.natAbs ≤ 2^c) :
    padicValNat 2 a.natAbs ≤ c := by
  have hd : 2^(padicValNat 2 a.natAbs) ∣ a.natAbs :=
    (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr ha)).mpr le_rfl
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hd).trans hh)

private lemma strip_val {a b : ℤ} (ha : a ≠ 0) (hh : padicValNat 2 a.natAbs ≤ c)
    (h : (2:ℤ)^(v+c) ∣ a*b) : (2:ℤ)^v ∣ b := by
  by_cases hb : b = 0
  · simp [hb]
  have ha' := Int.natAbs_ne_zero.mpr ha
  have hb' := Int.natAbs_ne_zero.mpr hb
  rw [dvd_pow_iff (mul_ne_zero ha hb),Int.natAbs_mul,padicValNat.mul ha' hb'] at h
  rw [dvd_pow_iff hb]
  omega

lemma strip {a b : ℤ} (ha : a ≠ 0) (hh : a.natAbs ≤ 2^c)
    (h : (2:ℤ)^(v+c) ∣ a*b) : (2:ℤ)^v ∣ b :=
  strip_val ha (val_le ha hh) h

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

private lemma weaker {x : ℤ} {n m : ℕ} (h : n ≤ m)
    (hd : (2:ℤ)^m ∣ x) : (2:ℤ)^n ∣ x := (pow_dvd_pow _ h).trans hd

private lemma strip_jet {w b : ℕ} (h : P = (X-C y)*Q+C e) (hne : x ≠ y)
    (hxy : padicValNat 2 (x-y).natAbs ≤ w) (hw : w ≤ c)
    (he : (2:ℤ)^(v+(b+w)) ∣ e)
    (hj : c*j ≤ b)
    (hp : ∀ i ≤ j, (2:ℤ)^(v+(b+w-c*i)) ∣ (taylor x P).coeff i) :
    (2:ℤ)^(v+(b-c*j)) ∣ (taylor x Q).coeff j := by
  induction j with
  | zero =>
    apply strip_val (sub_ne_zero.mpr hne) hxy
    have h₀ := hp 0 le_rfl
    rw [jet_zero h,mul_zero,Nat.sub_zero] at h₀
    rw [mul_zero,Nat.sub_zero,add_assoc]
    exact (dvd_add_left he).mp h₀
  | succ j ih =>
    rw [Nat.mul_succ] at hj
    have hh := ih (by omega) (fun i hi => hp i (by omega))
    have hs := hp _ le_rfl
    rw [jet_succ h,Nat.mul_succ] at hs
    apply strip_val (sub_ne_zero.mpr hne) hxy
    rw [Nat.mul_succ]
    have hq := weaker (show v+(b-(c*j+c))+w ≤ v+(b-c*j) by omega) hh
    exact (dvd_add_right hq).mp (weaker (by omega) hs)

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

/-- Cost of removing the node y at the remaining node z.
A repeated node removes one derivative and is charged c bits. -/
def weight (c : ℕ) (z y : ℤ) := if z = y then c else padicValNat 2 (z-y).natAbs

def cost (c : ℕ) (s : Multiset ℤ) (z : ℤ) := (s.map (weight c z)).sum

private lemma cost_cons (s : Multiset ℤ) (z y : ℤ) :
    cost c (y ::ₘ s) z = cost c s z + weight c z y := by
  simp [cost,Nat.add_comm]

private lemma cost_ge (s : Multiset ℤ) (z : ℤ) : c*s.count z ≤ cost c s z := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons y s ih =>
    rw [cost_cons]
    rcases eq_or_ne z y with rfl|hne
    · simp only [Multiset.count_cons_self,Nat.mul_succ,weight,if_true]
      omega
    · rw [Multiset.count_cons_of_ne hne]
      omega

private lemma interpolate (s : Multiset ℤ) (hv : s.card ≤ v)
    (hsmall : ∀ a ∈ s, ∀ b ∈ s, weight c a b ≤ c)
    (heven : ∀ y ∈ s, 2 ∣ x-y)
    (hp : ∀ z ∈ s, ∀ i < s.count z,
      (2:ℤ)^(v+(cost c s z-c*i)) ∣ (taylor z P).coeff i) :
    ∀ j, (2:ℤ)^(s.card-j) ∣ (taylor x P).coeff j := by
  induction s using Multiset.strongInductionOn generalizing P with
  | _ s ih =>
    by_cases hs : s = 0
    · simp [hs]
    obtain ⟨y,hy,hmax⟩ := Multiset.exists_max_image (cost c s) hs
    obtain ⟨s,rfl⟩ : ∃ t, s = y ::ₘ t := ⟨_,(Multiset.cons_erase hy).symm⟩
    have he := hp y hy 0 (by simp)
    rw [taylor_coeff_zero,mul_zero,Nat.sub_zero] at he
    rw [Multiset.card_cons] at hv ⊢
    obtain ⟨Q,hQ⟩ := X_sub_C_dvd_sub_C_eval (p := P) (a := y)
    have h := sub_eq_iff_eq_add.mp hQ
    intro j
    apply restore h (weaker (by omega) he) (heven _ hy)
    have hmem (z : ℤ) (hz : z ∈ s) : z ∈ y ::ₘ s := Multiset.mem_cons_of_mem hz
    apply ih s (Multiset.lt_cons_self _ _) (by omega)
      (fun a ha b hb => hsmall a (hmem _ ha) b (hmem _ hb))
      (fun z hz => heven z (hmem _ hz))
    intro z hz i hi
    rcases eq_or_ne z y with rfl|hne
    · have ht := hp _ hy (i+1) (by simpa)
      rw [jet_succ h,sub_self,zero_mul,add_zero,cost_cons,weight,if_pos rfl,
        Nat.mul_succ,Nat.add_sub_add_right] at ht
      exact ht
    · have hw := hsmall _ (hmem _ hz) _ hy
      have hh : padicValNat 2 (z-y).natAbs ≤ weight c z y := by simp [weight,hne]
      have hl := hmax _ (hmem _ hz)
      rw [cost_cons] at hl
      apply strip_jet h hne hh hw (weaker (Nat.add_le_add_left hl v) he)
        ((Nat.mul_le_mul_left _ hi.le).trans (cost_ge _ _))
      intro r hr
      simpa only [cost_cons] using hp z (hmem _ hz) r
        (by rw [Multiset.count_cons_of_ne hne]; omega)

/-- Interpolate with separate precision budgets for each node. -/
theorem weighted_bound (s : Multiset ℤ)
    (hsmall : ∀ a ∈ s, ∀ b ∈ s, weight c a b ≤ c)
    (heven : ∀ y ∈ s, 2 ∣ x-y)
    (hp : ∀ z ∈ s, ∀ i < s.count z,
      (2:ℤ)^(s.card+cost c s z) ∣ (taylor z P).coeff i) (j : ℕ) :
    (2:ℤ)^(s.card-j) ∣ (taylor x P).coeff j := by
  apply interpolate s le_rfl hsmall heven _ j
  intro z hz i hi
  exact weaker (Nat.add_le_add_left (Nat.sub_le _ _) _) (hp z hz i hi)

/-- Coarse bound using only an archimedean diameter estimate. -/
theorem jet_bound (s : Multiset ℤ)
    (hsmall : ∀ a ∈ s, ∀ b ∈ s, (a-b).natAbs ≤ 2^c)
    (heven : ∀ y ∈ s, 2 ∣ x-y)
    (hp : ∀ z ∈ s, ∀ i < s.count z,
      (2:ℤ)^(s.card+c*s.card) ∣ (taylor z P).coeff i) (j : ℕ) :
    (2:ℤ)^(s.card-j) ∣ (taylor x P).coeff j := by
  have hw (a : ℤ) (ha : a ∈ s) (b : ℤ) (hb : b ∈ s) : weight c a b ≤ c := by
    by_cases h : a = b
    · simp [weight,h]
    · rw [weight,if_neg h]
      exact val_le (sub_ne_zero.mpr h) (hsmall a ha b hb)
  apply weighted_bound s hw heven _ j
  intro z hz i hi
  have hcost : cost c s z ≤ c*s.card := by
    have hb := hw z hz
    clear * - hb
    induction s using Multiset.induction_on with
    | empty => simp [cost]
    | @cons y s ih =>
      rw [cost_cons,Multiset.card_cons,Nat.mul_succ]
      exact Nat.add_le_add (ih (fun b h => hb _ (Multiset.mem_cons_of_mem h)))
        (hb _ (Multiset.mem_cons_self _ _))
  exact weaker (Nat.add_le_add_left hcost _) (hp z hz i hi)

end Bounds.Entropy.Padic
