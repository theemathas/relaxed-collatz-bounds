import Bounds.RatioFactor
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Two integral polynomials of small height taking very small values at the
same rational point cannot be coprime. We bound the Sylvester determinant
by evaluating its columns and multiplying the evaluation row by a large
power of two. -/
namespace Bounds.Ratio
open Polynomial Finset

private theorem det_bound {n H : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (h : ∀ i j, |A i j| ≤ (2:ℚ)^H) : |A.det| ≤ (2:ℚ)^((n+H)*n) := by
  have h' := Matrix.det_le (A := A) (abv := AbsoluteValue.abs) (x := (2:ℚ)^H) h
  rw [Fintype.card_fin, nsmul_eq_mul] at h'
  apply le_trans h'
  rw [add_mul, pow_add, pow_mul, pow_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left n.lt_two_pow_self.le n)

private theorem det_eval {n H B : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hn : 0 < n)
    (h : ∀ i j, |A i j| ≤ (2:ℚ)^H) (x : ℚ)
    (he : ∀ j, (2:ℚ)^B * |∑ i, x^i.val * A i j| ≤ 2^H) :
    (2:ℚ)^B * |A.det| ≤ 2^((n+H)*n) := by
  let z : Fin n := ⟨0,hn⟩
  let w : Fin n → ℚ := fun i => x^i.val
  let U := A.updateRow z ((2:ℚ)^B • ∑ i, w i • A i)
  have heq : U.det = (2:ℚ)^B * A.det := by
    unfold U
    rw [Matrix.det_updateRow_smul, Matrix.det_updateRow_sum]
    simp [w,z]
  rw [← abs_of_pos (show 0 < (2:ℚ)^B by positivity), ← abs_mul, ← heq]
  apply det_bound
  intro i j
  by_cases hi : i = z
  · rw [hi, show U z = _ from Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (show 0 < (2:ℚ)^B by positivity)]
    simpa only [sum_apply, Pi.smul_apply, smul_eq_mul, w] using he j
  · rw [show U i = A i from Matrix.updateRow_ne hi]
    exact h i j

private theorem eval_col {m n a : ℕ} (ha : m+n ≤ a) {p : ℚ[X]} (hd : p.natDegree ≤ n) (k : Fin m)
    (x : ℚ) :
    (∑ i : Fin a, x^i.val *
      (if i.val ∈ Set.Icc k.val (k.val+n) then p.coeff (i.val-k.val) else 0)) =
        x^k.val * eval x p := by
  have hdeg : (X^k.val * p).natDegree < a := by
    apply lt_of_le_of_lt (natDegree_mul_le ..)
    rw [natDegree_X_pow]
    omega
  rw [← eval_X_pow, ← eval_mul, eval_eq_sum_range' hdeg,
    ← Fin.sum_univ_eq_sum_range (fun i : ℕ => ((X:ℚ[X])^k.val * p).coeff i * x^i) a]
  apply sum_congr rfl
  intro i _
  rw [coeff_X_pow_mul', mul_comm]
  simp only [Set.mem_Icc]
  by_cases hl : k.val ≤ i.val
  · by_cases hu : i.val ≤ k.val + n
    · simp [hl,hu]
    · simp [hl,hu,coeff_eq_zero_of_natDegree_lt (p:=p) (n:=i.val-k.val) (by omega)]
  · simp [hl]

private theorem small_col {m n E d a : ℕ} (ha : m+n ≤ a) {x : ℚ} {p : ℚ[X]} (hd : p.natDegree ≤ n)
    (k : Fin m) (hm : m ≤ d) (hx : |x| ≤ 4) (he : (2:ℚ)^E * |eval x p| < 1) :
    (2:ℚ)^E * |∑ i : Fin a, x^i.val *
      (if i.val ∈ Set.Icc k.val (k.val+n) then p.coeff (i.val-k.val) else 0)| ≤ 2^(2*d) := by
  rw [eval_col ha hd, abs_mul, abs_pow, mul_left_comm, pow_mul, show (2:ℚ)^2 = 4 by norm_num]
  apply le_trans (mul_le_mul_of_nonneg_left he.le (by positivity))
  rw [mul_one]
  exact (pow_le_pow_left₀ (abs_nonneg _) hx _).trans
    (pow_le_pow_right₀ (by norm_num) (k.isLt.le.trans hm))

/-- A separation bound with a common degree cap. -/
theorem collide {p q : ℤ[X]} {d H E : ℕ} {x : ℚ} (hd : 0 < p.natDegree)
    (hp : Small p H) (hq : Small q H)
    (hp' : p.natDegree ≤ d) (hq' : q.natDegree ≤ d)
    (hx : |x| ≤ 4) (hpx : (2:ℚ)^E * |eval x (rat p)| < 1)
    (hqx : (2:ℚ)^E * |eval x (rat q)| < 1) (hE : (4*d+H)*(2*d) < E) :
    ¬ IsCoprime (rat p) (rat q) := by
  intro hco
  let m := p.natDegree
  let n := q.natDegree
  let A := sylvester (rat p) (rat q) m n
  have hA : ∀ i j, |A i j| ≤ (2:ℚ)^(2*d+H) := by
    intro i j
    have hle : (2:ℚ)^H ≤ 2^(2*d+H) := pow_le_pow_right₀ (by norm_num) (by omega)
    induction j using Fin.addCases with
    | left k =>
      simp only [A, sylvester, Matrix.of_apply, Fin.addCases_left]
      split
      · exact (hq.cast _).trans hle
      · rw [abs_zero]; positivity
    | right k =>
      simp only [A, sylvester, Matrix.of_apply, Fin.addCases_right]
      split
      · exact (hp.cast _).trans hle
      · rw [abs_zero]; positivity
  have hv : ∀ j, (2:ℚ)^E * |∑ i, x^i.val * A i j| ≤ 2^(2*d+H) := by
    intro j
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (Nat.le_add_right (2*d) H))
    induction j using Fin.addCases with
    | left k =>
      simp only [A, sylvester, Matrix.of_apply, Fin.addCases_left]
      exact small_col (n:=n) (a:=m+n) le_rfl (degree_rat q).le k hp' hx hqx
    | right k =>
      simp only [A, sylvester, Matrix.of_apply, Fin.addCases_right]
      exact small_col (n:=m) (a:=m+n) (Nat.add_comm n m).le (degree_rat p).le k hq' hx hpx
  have hdet : 1 ≤ |A.det| := by
    have hne := resultant_ne_zero _ _ hco
    rw [degree_rat, degree_rat] at hne
    change 1 ≤ |(rat p).resultant (rat q) m n|
    unfold rat at *
    rw [resultant_map_map] at hne ⊢
    simp only [Int.coe_castRingHom] at hne ⊢
    exact_mod_cast Int.one_le_abs (show p.resultant q m n ≠ 0 by exact_mod_cast hne)
  have hlt : (m+n+(2*d+H))*(m+n) < E := by
    apply lt_of_le_of_lt _ hE
    unfold m n
    exact Nat.mul_le_mul (by omega) (by omega)
  exact (pow_lt_pow_right₀ (by norm_num : (1:ℚ) < 2) hlt).not_ge
    ((le_mul_of_one_le_right (by positivity) hdet).trans
      (det_eval A (by unfold m; omega) hA x hv))

end Bounds.Ratio
