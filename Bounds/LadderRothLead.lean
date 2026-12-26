import Bounds.LadderRothPivot
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-! Specialize the variables on a monomial curve. Extract the lowest
power from each column, so the constant matrix is the minor on the
chosen pivots. -/

noncomputable section
namespace Bounds.Roth
open Finset Matrix Polynomial

variable {U E : Type} [Fintype U] [AddCommGroup E] [Module ℚ E] {r : ℕ}
    {c : U → E} {w : U → ℕ}

theorem rows_det {A : Matrix (Fin r) (Fin r) ℚ} (h : LinearIndependent ℚ A.row) :
    A.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det A).mp (linearIndependent_rows_iff_isUnit.mp h)).ne_zero

private theorem poly_detect (A : Matrix (Fin r) (Fin r) ℚ[X])
    (h : (A.map (Polynomial.evalRingHom 0)).det ≠ 0) :
    ∃ t : ℚ, t ≠ 0 ∧ (A.map (Polynomial.evalRingHom t)).det ≠ 0 := by
  by_contra! he
  have hp : X*A.det = 0 := by
    apply Polynomial.funext
    intro x
    rw [eval_mul,eval_X,eval_zero]
    by_cases hx : x = 0
    · simp [hx]
    have e := he x hx
    change ((evalRingHom x).mapMatrix A).det = 0 at e
    rw [←RingHom.map_det] at e
    change eval x A.det = 0 at e
    rw [e,mul_zero]
  have h' : A.det = 0 := (mul_eq_zero.mp hp).resolve_left X_ne_zero
  change ((evalRingHom (0:ℚ)).mapMatrix A).det ≠ 0 at h
  rw [←RingHom.map_det,h',map_zero] at h
  exact h rfl

private def lowPart (p : Pivot c w r) (f : Fin r → U → ℚ) :
    Matrix (Fin r) (Fin r) ℚ[X] :=
  Matrix.of fun i k =>
    ∑ a : U, C (f i a*p.coeff a k)*X^(w a - w (p.pick k))

private theorem low_eval (p : Pivot c w r) (f : Fin r → U → ℚ)
    (t : ℚ) (i k : Fin r) :
    ((lowPart p f).map (Polynomial.evalRingHom t)) i k =
      ∑ a : U, f i a*p.coeff a k*t^(w a - w (p.pick k)) := by
  simp only [Matrix.map_apply,lowPart,Matrix.of_apply,map_sum,map_mul,map_pow]
  simp

private theorem low_zero (hw : Function.Injective w) (p : Pivot c w r)
    (f : Fin r → U → ℚ) :
    (lowPart p f).map (Polynomial.evalRingHom 0) =
      Matrix.of (fun i k => f i (p.pick k)) := by
  classical
  ext i k
  rw [low_eval,sum_eq_single (p.pick k)]
  · simp [p.first]
  · intro a _ h
    by_cases he : p.coeff a k = 0
    · simp [he]
    have hp : 0 < w a - w (p.pick k) := Nat.sub_pos_of_lt
      (lt_of_le_of_ne (p.low a k he) (fun h' => h (hw h'.symm)))
    simp [zero_pow hp.ne']
  simp

theorem Pivot.detect (hw : Function.Injective w) (p : Pivot c w r)
    (f : Fin r → U → ℚ)
    (h : (Matrix.of (fun i k => f i (p.pick k))).det ≠ 0) :
    ∃ t : ℚ, (Matrix.of (fun i k =>
      ∑ a : U, f i a * t^(w a) * p.coeff a k)).det ≠ 0 := by
  obtain ⟨t,ht,hA⟩ := poly_detect (lowPart p f) (by rw [low_zero hw]; exact h)
  let D : Fin r → ℚ := fun k => t^(w (p.pick k))
  have he :
      (Matrix.of (fun i k => ∑ a : U, f i a * t^(w a) * p.coeff a k)) =
      (lowPart p f).map (Polynomial.evalRingHom t) * diagonal D := by
    ext i k
    rw [Matrix.of_apply,Matrix.mul_diagonal,low_eval,Finset.sum_mul]
    apply sum_congr rfl
    intro a _
    by_cases hz : p.coeff a k = 0
    · simp [hz]
    unfold D
    rw [mul_assoc (f i a*p.coeff a k),←pow_add,Nat.sub_add_cancel (p.low a k hz)]
    ring
  refine ⟨t,?_⟩
  rw [he,Matrix.det_mul,det_diagonal]
  exact mul_ne_zero hA (prod_ne_zero_iff.mpr (fun k _ => pow_ne_zero _ ht))

end Bounds.Roth
