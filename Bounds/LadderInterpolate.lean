import Bounds.LadderHeight
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# A small polynomial satisfying the individual congruences

Use the integer-valued binomial basis in a simultaneous pigeonhole
argument. This avoids needing e log n bits to bound values of a
degree e polynomial in the monomial basis.
-/

namespace Bounds.Ladder
open Finset Polynomial

private noncomputable def bin (j : ℕ) : ℚ[X] :=
  C ((j.factorial:ℚ)⁻¹) * descPochhammer ℚ j

private theorem bin_eval (x j : ℕ) : eval (x:ℚ) (bin j) = x.choose j := by
  rw [bin,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  field_simp

private theorem bin_deg (j : ℕ) : (bin j).natDegree ≤ j :=
  (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree ℚ j).le

private def value {e n : ℕ} (v : Fin e → Fin (2^(4*n))) (x : ℕ) :=
  ∑ j, (v j).val * x.choose j.val

private noncomputable def poly {e n : ℕ} (v : Fin e → Fin (2^(4*n))) : ℚ[X] :=
  ∑ j, C ((v j).val:ℚ) * bin j.val

private theorem poly_eval {e n : ℕ} (v : Fin e → Fin (2^(4*n))) (x : ℕ) :
    eval (x:ℚ) (poly v) = value v x := by
  simp [poly,value,eval_finset_sum,bin_eval]

private theorem poly_deg {e n : ℕ} (v : Fin e → Fin (2^(4*n))) :
    (poly v).natDegree ≤ e-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans ((bin_deg i.val).trans (by omega))

private theorem value_bound {e n x : ℕ} (v : Fin e → Fin (2^(4*n)))
    (he : e ≤ n) (hx : x < n) :
    value v x ≤ 2^(6*n) := by
  calc
    _ ≤ ∑ _j : Fin e, 2^(4*n) * 2^n :=
      sum_le_sum (fun j _ => Nat.mul_le_mul (v j).isLt.le ((Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right (by decide) hx.le)))
    _ = e * (2^(4*n) * 2^n) := by simp
    _ ≤ 2^n * (2^(4*n) * 2^n) :=
      Nat.mul_le_mul_right _ (he.trans Nat.lt_two_pow_self.le)
    _ = _ := by rw [← pow_add,← pow_add,show n+(4*n+n) = 6*n by omega]

private theorem poly_inj {e n : ℕ} : Function.Injective (poly (e:=e) (n:=n)) := by
  intro v w heq
  suffices h : ∀ i : Fin e, v i = w i from funext h
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let f := fun j : Fin e => ((v j).val:ℤ) * i.val.choose j.val -
      (w j).val * i.val.choose j.val
    have hs : ∑ j, f j = 0 := by
      have hv : value v i.val = value w i.val := by
        apply Nat.cast_injective (R:=ℚ)
        rw [← poly_eval,← poly_eval,heq]
      unfold f
      rw [sum_sub_distrib,sub_eq_zero]
      unfold value at hv
      exact_mod_cast hv
    rw [sum_eq_single i] at hs
    · apply Fin.ext
      simpa [f,sub_eq_zero] using hs
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with h|h
      · simp [f,ih j h]
      · simp [f,Nat.choose_eq_zero_of_lt (show i.val < j.val from h)]
    · simp

private theorem table_collision {U : Finset ℕ} {q n e : ℕ}
    (hsize : (∏ i ∈ U, adjust U q i) < 2^(4*n*e)) :
    ∃ v w : Fin e → Fin (2^(4*n)), v ≠ w ∧
      ∀ i ∈ U, (adjust U q i:ℤ) ∣ (value v i:ℤ) - value w i := by
  let tab (v : Fin e → Fin (2^(4*n))) (i : U) : Fin (adjust U q i) :=
    ⟨value v i % adjust U q i, Nat.mod_lt _ (adjust_pos _ _ _)⟩
  have hc : Fintype.card ((i : U) → Fin (adjust U q i)) <
      Fintype.card (Fin e → Fin (2^(4*n))) := by
    rw [Fintype.card_pi, Fintype.card_fun]
    simp only [Fintype.card_fin,univ_eq_attach,prod_attach,← pow_mul]
    exact hsize
  obtain ⟨v,w,hvw,he⟩ := Fintype.exists_ne_map_eq_of_card_lt tab hc
  refine ⟨v,w,hvw,?_⟩
  intro i hi
  rw [← Nat.modEq_iff_dvd]
  exact congrArg Fin.val (congrFun he.symm ⟨i,hi⟩)

/-- A nonzero polynomial of degree below e with all the required
congruences and with values of at most 6n bits on [0,n). -/
theorem small_polynomial {U : Finset ℕ} {q n e : ℕ} (hU : U ⊆ range n)
    (he : 0 < e) (he' : e ≤ U.card)
    (hsize : (∏ i ∈ U, adjust U q i) < 2^(4*n*e)) :
    ∃ P : ℚ[X], ∃ f : ℕ → ℤ, P.natDegree ≤ e-1 ∧ (∃ i ∈ U, f i ≠ 0) ∧
      ∀ i ∈ U, eval (i:ℚ) P = f i ∧ (f i).natAbs ≤ 2^(6*n) ∧
        (adjust U q i:ℤ) ∣ f i := by
  obtain ⟨v,w,hvw,hdiv⟩ := table_collision hsize
  let f := fun i => (value v i:ℤ) - value w i
  let P := poly v - poly w
  have hd : P.natDegree ≤ e-1 :=
    (natDegree_sub_le _ _).trans (max_le (poly_deg v) (poly_deg w))
  have hv (i : ℕ) : eval (i:ℚ) P = f i := by
    unfold P f
    rw [eval_sub,poly_eval,poly_eval]
    push_cast
    rfl
  refine ⟨P,f,hd,?_,?_⟩
  · by_contra! hz
    have hd' : P.degree < U.card :=
      degree_le_natDegree.trans_lt (by exact_mod_cast (show P.natDegree < U.card by omega))
    have hp : P = 0 := by
      rw [Lagrange.eq_interpolate_of_eval_eq (v:=fun i : ℕ => (i:ℚ)) (0 : ℕ → ℚ)
        Nat.cast_injective.injOn hd' (by intro i hi; simp [hv i,hz i hi])]
      simp
    exact hvw (poly_inj (sub_eq_zero.mp hp))
  · intro i hi
    have hen := he'.trans ((card_le_card hU).trans (card_range n).le)
    have h₁ := value_bound v hen (mem_range.mp (hU hi))
    have h₂ := value_bound w hen (mem_range.mp (hU hi))
    exact ⟨hv i, by unfold f; omega, hdiv i hi⟩

theorem lagrange_vanish {U : Finset ℕ} {P : ℚ[X]} {j : ℕ}
    (h : P.natDegree + j < U.card-1) :
    (∑ i ∈ U, eval (i:ℚ) P * i.choose j / (lag U i:ℚ)) = 0 := by
  have hd : (P*bin j).natDegree < U.card-1 :=
    (natDegree_mul_le.trans (Nat.add_le_add_left (bin_deg j) _)).trans_lt h
  have hd' : (P*bin j).degree < U.card :=
    degree_le_natDegree.trans_lt (by exact_mod_cast (show (P*bin j).natDegree < U.card by omega))
  have he := Lagrange.coeff_eq_sum (v:=fun i : ℕ => (i:ℚ)) Nat.cast_injective.injOn hd'
  rw [coeff_eq_zero_of_natDegree_lt hd] at he
  simpa [lag,eval_mul,bin_eval] using he.symm

end Bounds.Ladder
