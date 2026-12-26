import Bounds.RatioSeparation
import Mathlib.Data.Fintype.BigOperators

/-!
# Resultant separation with unequal degree and height bounds

The determinant pays the sum of the logarithmic column norms.
For polynomials of degrees m,n and coefficient bounds 2^A,2^B,
this leads to the cross term n A + m B rather than twice the
larger degree times the larger height.
-/

namespace Bounds.Ratio.Weighted
open Polynomial Finset

private theorem columns {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    |A.det| ≤ ∏ j, ∑ i, |A i j| := by
  classical
  let e := fun σ : Equiv.Perm (Fin n) => fun i => σ i
  have he : Function.Injective e := fun _ _ h => Equiv.ext (congrFun h)
  rw [Fintype.prod_sum, Matrix.det_apply]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ i, A (σ i) i| :=
      abs_sum_le_sum_abs _ _
    _ = ∑ f ∈ univ.image e, ∏ i, |A (f i) i| := by
      rw [sum_image (he.injOn)]
      refine sum_congr rfl (fun σ _ => ?_)
      change (AbsoluteValue.abs : AbsoluteValue ℚ ℚ)
        (Equiv.Perm.sign σ • ∏ i, A (σ i) i) = _
      rw [AbsoluteValue.map_units_int_smul, AbsoluteValue.map_prod]
      rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => prod_nonneg (fun _ _ => abs_nonneg _))

private theorem col_size {a n H : ℕ} {p : ℤ[X]} (hp : Small p H) (k : ℕ) :
    (∑ i : Fin a, |if i.val ∈ Set.Icc k (k+n) then (rat p).coeff (i.val-k) else 0|) ≤
      2^(H+n) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => |if i ∈ Set.Icc k (k+n)
      then (rat p).coeff (i-k) else 0|)]
  calc
    _ ≤ ∑ i ∈ range a, if i ∈ Set.Icc k (k+n) then (2:ℚ)^H else 0 := by
      apply sum_le_sum
      intro i _
      split
      · exact hp.cast _
      · exact abs_zero.le
    _ ≤ ∑ _i ∈ Icc k (k+n), (2:ℚ)^H := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_Icc.mpr (mem_filter.mp hi).2) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [sum_const,Nat.card_Icc,show k+n+1-k=n+1 by omega,nsmul_eq_mul,pow_add,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)

private theorem eval_row {a H : ℕ} {z : Fin a} {A : Matrix (Fin a) (Fin a) ℚ}
    {u : Fin a → ℚ} (j : Fin a)
    (hA : (∑ i, |A i j|) ≤ 2^H) (hu : |u j| ≤ 1) :
    (∑ i, |(A.updateRow z u) i j|) ≤ 2^(H+1) := by
  calc
    _ ≤ ∑ i, (|A i j| + if i=z then (1:ℚ) else 0) := by
      apply sum_le_sum
      intro i _
      by_cases h : i=z
      · rw [h, Matrix.updateRow_self, if_pos rfl]
        exact hu.trans (le_add_of_nonneg_left (abs_nonneg _))
      · rw [Matrix.updateRow_ne h, if_neg h, add_zero]
    _ ≤ _ := by
      rw [sum_add_distrib,pow_succ]
      simp only [sum_ite_eq', mem_univ, if_true]
      linarith [show (1:ℚ) ≤ 2^H from one_le_pow₀ (by norm_num)]

private theorem res_bound {p q : ℤ[X]} {m n H K : ℕ}
    (hp : Small p H) (hq : Small q K)
    (z : Fin (m+n)) (u : Fin (m+n) → ℚ) (hu : ∀ j, |u j| ≤ 1) :
    |((sylvester (rat p) (rat q) m n).updateRow z u).det| ≤
      (2:ℚ)^((K+n+1)*m+(H+m+1)*n) := by
  refine (columns _).trans ?_
  rw [Fin.prod_univ_add, pow_add, pow_mul, pow_mul]
  apply mul_le_mul _ _ (prod_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  · rw [show ((2:ℚ)^(K+n+1))^m = ∏ _i : Fin m, (2:ℚ)^(K+n+1) by simp]
    refine prod_le_prod (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (fun j _ => ?_)
    apply eval_row _ _ (hu _)
    simpa only [sylvester, Matrix.of_apply, Fin.addCases_left] using
      col_size (a:=m+n) (n:=n) hq j.val
  · rw [show ((2:ℚ)^(H+m+1))^n = ∏ _i : Fin n, (2:ℚ)^(H+m+1) by simp]
    refine prod_le_prod (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (fun j _ => ?_)
    apply eval_row _ _ (hu _)
    simpa only [sylvester, Matrix.of_apply, Fin.addCases_right] using
      col_size (a:=m+n) (n:=m) hp j.val

/-- Asymmetric resultant bound. -/
theorem collide {p q : ℤ[X]} {d H K E : ℕ} {x : ℚ}
    (hd : 0 < p.natDegree) (hp : Small p H) (hq : Small q K)
    (hp' : p.natDegree ≤ d) (hq' : q.natDegree ≤ d)
    (hx : |x| ≤ 4)
    (hpx : (2:ℚ)^(2*d+E) * |eval x (rat p)| < 1)
    (hqx : (2:ℚ)^(2*d+E) * |eval x (rat q)| < 1)
    (hE : (K+q.natDegree+1)*p.natDegree + (H+p.natDegree+1)*q.natDegree < E) :
    ¬ IsCoprime (rat p) (rat q) := by
  intro hco
  let m := p.natDegree
  let n := q.natDegree
  let z : Fin (m+n) := ⟨0,by unfold m; omega⟩
  let A := sylvester (rat p) (rat q) m n
  let u := (2:ℚ)^E • ∑ i : Fin (m+n), x^i.val • A i
  have hu (j : Fin (m+n)) : |u j| ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℚ)^(2*d) by positivity)
    simp only [u,Pi.smul_apply,smul_eq_mul,sum_apply,abs_mul,
      abs_of_pos (show 0 < (2:ℚ)^E by positivity), ← mul_assoc, ← pow_add, mul_one]
    induction j using Fin.addCases with
    | left k =>
      simpa only [A,sylvester, Matrix.of_apply, Fin.addCases_left] using
        small_col (a:=m+n) (by omega) (degree_rat q).le k hp' hx hqx
    | right k =>
      simpa only [A,sylvester, Matrix.of_apply, Fin.addCases_right] using
        small_col (a:=m+n) (by omega) (degree_rat p).le k hq' hx hpx
  have he : (A.updateRow z u).det = (2:ℚ)^E * A.det := by
    rw [show u = (2:ℚ)^E • ∑ i : Fin (m+n), x^i.val • A i by rfl,
      Matrix.det_updateRow_smul, Matrix.det_updateRow_sum]
    simp [z]
  have hlo : 1 ≤ |A.det| := by
    have hn := resultant_ne_zero _ _ hco
    rw [degree_rat,degree_rat] at hn
    change 1 ≤ |(rat p).resultant (rat q) m n|
    unfold rat at *
    rw [resultant_map_map] at hn ⊢
    simp only [Int.coe_castRingHom] at hn ⊢
    exact_mod_cast Int.one_le_abs (show p.resultant q m n ≠ 0 by exact_mod_cast hn)
  have hhi := res_bound hp hq z u hu
  rw [he,abs_mul,abs_of_pos (by positivity : (0:ℚ)<2^E)] at hhi
  exact (pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2) hE).not_ge
    ((le_mul_of_one_le_right (by positivity) hlo).trans hhi)

end Bounds.Ratio.Weighted
