import Bounds.EntropyPadicMoment
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-! An elementary zero estimate along a geometric progression, part I.
In a rectangle of monomials, the Euler derivatives in a fixed
direction remain independent over ℚ[X] up to the number of active columns,
when the monomial exponents in that direction are distinct. Taking the least nonzero
X coefficient reduces the claim to univariate polynomial interpolation. -/

noncomputable section
namespace Bounds.Entropy.Padic
open Finset Polynomial Module

variable {I J N R k : ℕ} {c : Fin I × Fin J → ℤ}

def exponent (k : ℕ) (u : Fin I × Fin J) : ℕ := u.1.val + k*u.2.val

theorem exponent_inj (hk : I ≤ k) :
    Function.Injective (exponent (I:=I) (J:=J) k) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  simp only [exponent] at h
  have he : j = j' := by
    apply Fin.ext
    rcases lt_trichotomy j.val j'.val with hlt|he|hgt
    · have := Nat.mul_le_mul_left k hlt
      rw [Nat.mul_succ] at this
      omega
    · exact he
    · have := Nat.mul_le_mul_left k hgt
      rw [Nat.mul_succ] at this
      omega
  subst j'
  have : i = i' := Fin.ext (by omega)
  rw [this]

variable {n : Fin I × Fin J → ℕ}

def active (c : Fin I × Fin J → ℤ) : Finset (Fin J) :=
  univ.filter fun j => ∃ i, c (i,j) ≠ 0

def column (c : Fin I × Fin J → ℤ) (n : Fin I × Fin J → ℕ) (j : Fin J) (a r : ℕ) : ℚ[X] :=
  ∑ i : Fin I, monomial (i.val+a) ((c (i,j):ℚ)*(n (i,j):ℚ)^r)

def combine (c : Fin I × Fin J → ℤ) (n : Fin I × Fin J → ℕ) (d : Fin N × Fin R → ℚ) (j : Fin J) : ℚ[X] :=
  ∑ u, d u • column c n j u.1.val u.2.val

lemma combine_degree (d : Fin N × Fin R → ℚ) (j : Fin J) (n : Fin I × Fin J → ℕ) :
    (combine c n d j).natDegree ≤ I + N - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro u _
  refine (natDegree_smul_le ..).trans ?_
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans (by omega)

lemma inactive {j : Fin J} (hj : j ∉ active c) (d : Fin N × Fin R → ℚ) (n : Fin I × Fin J → ℕ) :
    combine c n d j = 0 := by
  simp [active] at hj
  simp [combine,column,hj]

private lemma pivot {j : Fin J} (hj : j ∈ active c) :
    ∃ i : Fin I, c (i,j) ≠ 0 ∧ ∀ i' : Fin I, c (i',j) ≠ 0 → i.val ≤ i'.val := by
  let s := univ.filter (fun i => c (i,j) ≠ 0)
  obtain ⟨i,hi⟩ := (mem_filter.mp hj).2
  obtain ⟨i,hi,hmin⟩ := exists_min_image s Fin.val ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  exact ⟨i,(mem_filter.mp hi).2, fun i' hi' => hmin i' (mem_filter.mpr ⟨mem_univ _,hi'⟩)⟩

private lemma leading {j : Fin J} {i : Fin I}
    (hmin : ∀ i' : Fin I, c (i',j) ≠ 0 → i.val ≤ i'.val)
    {d : Fin N × Fin R → ℚ} {a : Fin N}
    (hfirst : ∀ u : Fin N × Fin R, d u ≠ 0 → a.val ≤ u.1.val) :
    (combine c n d j).coeff (i.val+a.val) =
      c (i,j) * ∑ r : Fin R, d (a,r) * (n (i,j):ℚ)^r.val := by
  rw [combine,Fintype.sum_prod_type,finset_sum_coeff,sum_eq_single a]
  · rw [finset_sum_coeff,mul_sum]
    apply sum_congr rfl
    intro r _
    rw [coeff_smul,smul_eq_mul,column,finset_sum_coeff,sum_eq_single i]
    · rw [coeff_monomial,if_pos rfl]
      ring
    · intro l _ hli
      rw [coeff_monomial,if_neg]
      exact fun h => hli (Fin.ext (Nat.add_right_cancel h))
    · simp
  · intro b _ hba
    rw [finset_sum_coeff]
    apply sum_eq_zero
    intro r _
    by_cases hr : d (b,r) = 0
    · simp [hr]
    have hab := hfirst (b,r) hr
    dsimp only at hab
    rw [coeff_smul,column,finset_sum_coeff]
    apply smul_eq_zero_of_right
    apply sum_eq_zero
    intro l _
    by_cases hl : c (l,j) = 0
    · simp [hl]
    have := hmin l hl
    rw [coeff_monomial,if_neg]
    intro h
    dsimp only at h
    exact hba (Fin.ext (by omega))
  · simp

private lemma independent (hk : Function.Injective n) (hR : R = (active c).card)
    (d : Fin N × Fin R → ℚ) (hd : ∀ j, combine c n d j = 0) : d = 0 := by
  by_contra hn
  obtain ⟨u,hu⟩ := Function.ne_iff.mp hn
  let s := univ.filter fun u => d u ≠ 0
  obtain ⟨⟨a,r⟩,ha,hmin⟩ := exists_min_image s (fun u => u.1.val)
    ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have hfirst (u : Fin N × Fin R) (hu : d u ≠ 0) : a.val ≤ u.1.val :=
    hmin u (mem_filter.mpr ⟨mem_univ _,hu⟩)
  let p : ℚ[X] := ∑ t : Fin R, monomial t.val (d (a,t))
  choose i hi hil using (fun j : ↥(active c) => pivot j.property)
  let f (j : ↥(active c)) := (n (i j,j.val) : ℚ)
  have hf : Function.Injective f := by
    intro j j' h
    unfold f at h
    have he : n (i j,j.val) = n (i j',j'.val) := by exact_mod_cast h
    exact Subtype.ext (congrArg Prod.snd (hk he))
  have hz (j : ↥(active c)) : p.eval (f j) = 0 := by
    have h := leading (n:=n) (hil j) hfirst
    rw [hd,coeff_zero] at h
    unfold p
    rw [eval_finset_sum]
    simp only [eval_monomial]
    exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hi j)
  have hdegree : p.natDegree ≤ R - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro t _
    exact (natDegree_monomial_le _).trans (by omega)
  have hp := p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero hf hz
    (by rw [Fintype.card_coe]; have := r.isLt; omega)
  have hc := congrArg (fun q : ℚ[X] => q.coeff r.val) hp
  dsimp only [p] at hc
  rw [finset_sum_coeff,sum_eq_single r,coeff_monomial,if_pos rfl,coeff_zero] at hc
  · exact (mem_filter.mp ha).2 hc
  · intro t _ htr
    rw [coeff_monomial,if_neg (fun h => htr (Fin.ext h))]
  · simp

/-- Eliminate every other column by a combination with X degree
below I*J and Euler derivative order below J. -/
theorem isolate (hk : Function.Injective n) (hc : c ≠ 0) :
    ∃ (j : Fin J) (d : Fin (I*J) × Fin (active c).card → ℚ),
      combine c n d j ≠ 0 ∧ ∀ l, l ≠ j → combine c n d l = 0 := by
  classical
  obtain ⟨⟨i,j⟩,hij⟩ := Function.ne_iff.mp hc
  have hj : j ∈ active c := mem_filter.mpr ⟨mem_univ _,i,hij⟩
  let D := (active c).erase j
  let V (u : Fin (I*J) × Fin (active c).card) (w : ↥D × Fin (I + I*J)) :=
    (column c n w.1.val u.1.val u.2.val).coeff w.2.val
  by_contra hn
  have hV : LinearIndependent ℚ V := by
    apply Fintype.linearIndependent_iff.mpr
    intro d hd
    have hother (l : Fin J) (hl : l ≠ j) : combine c n d l = 0 := by
      by_cases hl' : l ∈ active c
      · have hD : l ∈ D := mem_erase.mpr ⟨hl,hl'⟩
        ext b
        rw [coeff_zero]
        by_cases hb : b < I + I*J
        · have h := congrFun hd (⟨l,hD⟩,⟨b,hb⟩)
          simpa only [V, sum_apply,Pi.smul_apply,Pi.zero_apply,combine,
            finset_sum_coeff,coeff_smul] using h
        · exact coeff_eq_zero_of_natDegree_lt ((combine_degree d l n).trans_lt
            (by have := i.isLt; omega))
      · exact inactive hl' d n
    have hchosen : combine c n d j = 0 := by
      by_contra h
      exact hn ⟨j,d,h,hother⟩
    have h := independent hk rfl d (fun l => by
      rcases eq_or_ne l j with rfl|hl
      · exact hchosen
      · exact hother l hl)
    simp [h]
  have h := hV.fintype_card_le_finrank
  rw [finrank_pi,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_coe,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at h
  have hd : D.card + 1 ≤ J := by
    rw [show D = _ from rfl,card_erase_add_one hj]
    exact (card_le_univ _).trans (by rw [Fintype.card_fin])
  rw [← show D.card + 1 = (active c).card from card_erase_add_one hj] at h
  nlinarith only [h, Nat.mul_le_mul_left I hd, i.isLt, Nat.zero_le i.val]

end Bounds.Entropy.Padic
