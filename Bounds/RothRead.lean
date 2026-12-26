import Bounds.RothBasic
import Bounds.RidoutProject

/-! Polynomial identities on rational tuples continue to hold under
linear coefficient tests. Take integer slices of the separated
determinant without increasing their heights. -/
noncomputable section
namespace Bounds.Roth
open Finset Polynomial
open scoped Classical

variable {U ι : Type} [Fintype U] [Fintype ι]

theorem read_one {c : U → ℚ} {m : U → ℕ}
    (h : ∀ x : ℚ, ∑ a, c a * x^(m a) = 0) (w : ℕ → ℚ) :
    ∑ a, c a * w (m a) = 0 := by
  have hp : Ridout.column m c = 0 := by
    apply Polynomial.funext
    intro x
    simpa [Ridout.column,eval_finset_sum,eval_monomial] using h x
  have hv := congrArg (Ridout.functional w) hp
  rw [Ridout.column,map_sum,map_zero] at hv
  simpa [Ridout.functional] using hv

omit [Fintype ι] in
private lemma read_set (s : Finset ι) (c : U → ℚ) (m : U → ι → ℕ)
    (h : ∀ x : ι → ℚ, ∑ a, c a * ∏ i ∈ s, x i ^ m a i = 0) (w : ι → ℕ → ℚ) :
    ∑ a, c a * ∏ i ∈ s, w i (m a i) = 0 := by
  induction s using Finset.induction_on generalizing c with
  | empty => simpa using h 0
  | @insert i s hi ih =>
    simp_rw [prod_insert hi,← mul_assoc]
    apply ih
    intro x
    have hh : ∀ z : ℚ, ∑ a, (c a * ∏ t ∈ s, x t ^ m a t) * z ^ m a i = 0 := by
      intro z
      refine Eq.trans ?_ (h (Function.update x i z))
      apply sum_congr rfl
      intro a _
      rw [prod_insert hi,Function.update_self,mul_right_comm,←mul_assoc]
      refine congrArg (_ * ·) (prod_congr rfl fun t ht => ?_)
      rw [Function.update_of_ne (ne_of_mem_of_not_mem ht hi)]
    refine Eq.trans ?_ (read_one hh (w i))
    exact sum_congr rfl fun _ _ => mul_right_comm ..

def powers (m : ι → ℕ) (x : ι → ℚ) := ∏ i, x i ^ m i

def eval2 (c : U → ℤ) (u : U → ι → ℕ) (v : U → ℕ)
    (w : (ι → ℕ) → ℚ) (z : ℕ → ℚ) :=
  ∑ a, (c a:ℚ) * w (u a) * z (v a)

private lemma lift_left (c : U → ℤ) (u : U → ι → ℕ) (v : U → ℕ)
    (z t : ℕ → ℚ) (A B : ℚ)
    (h : ∀ x, eval2 c u v (fun m => powers m x) z * A =
      eval2 c u v (fun m => powers m x) t * B)
    (w : ι → ℕ → ℚ) :
    eval2 c u v (fun m => ∏ i, w i (m i)) z * A =
      eval2 c u v (fun m => ∏ i, w i (m i)) t * B := by
  let g := fun a => (c a:ℚ) * (z (v a)*A - t (v a)*B)
  have hk (l) : eval2 c u v l z * A - eval2 c u v l t * B = ∑ a, g a * l (u a) := by
    simp only [eval2,Finset.sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    unfold g
    ring
  rw [← sub_eq_zero,hk]
  exact read_set univ g u (fun x => (hk (fun m => powers m x)).symm.trans (sub_eq_zero.mpr (h x))) w

omit [Fintype ι] in
private lemma lift_right (c : U → ℤ) (u : U → ι → ℕ) (v : U → ℕ)
    (z t : (ι → ℕ) → ℚ) (A B : ℚ)
    (h : ∀ y : ℚ, eval2 c u v z (fun m => y^m) * A =
      eval2 c u v t (fun m => y^m) * B)
    (w : ℕ → ℚ) :
    eval2 c u v z w * A = eval2 c u v t w * B := by
  let g := fun a => (c a:ℚ) * (z (u a)*A - t (u a)*B)
  have hk (l) : eval2 c u v z l * A - eval2 c u v t l * B = ∑ a, g a * l (v a) := by
    simp only [eval2,Finset.sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    unfold g
    ring
  rw [← sub_eq_zero,hk]
  exact read_one (c:=g) (m:=v) (fun y => (hk (fun m => y^m)).symm.trans (sub_eq_zero.mpr (h y))) w

def at2 (c : U → ℤ) (u : U → ι → ℕ) (v : U → ℕ) (x : ι → ℚ) (y : ℚ) :=
  eval2 c u v (fun m => powers m x) (fun k => y^k)

def separated (c : U → ℤ) (u : U → ι → ℕ) (v : U → ℕ) : Prop :=
  (∃ x y, at2 c u v x y ≠ 0) ∧ ∀ x y z w,
    at2 c u v x y * at2 c u v z w = at2 c u v x w * at2 c u v z y

theorem cross {c : U → ℤ} {u : U → ι → ℕ} {v : U → ℕ} (h : separated c u v)
    (a p : ι → ℕ → ℚ) (b q : ℕ → ℚ)
    (ha : eval2 c u v (fun m => ∏ i, a i (m i)) q ≠ 0)
    (hb : eval2 c u v (fun m => ∏ i, p i (m i)) b ≠ 0) :
    eval2 c u v (fun m => ∏ i, a i (m i)) b ≠ 0 := by
  obtain ⟨x,y,hxy⟩ := h.1
  have key (f : ι → ℕ → ℚ) (g : ℕ → ℚ) :
      eval2 c u v (fun m => ∏ i, f i (m i)) g * at2 c u v x y =
      eval2 c u v (fun m => ∏ i, f i (m i)) (fun t => y^t) *
        eval2 c u v (fun m => powers m x) g := by
    apply lift_left
    intro z
    rw [mul_comm (eval2 c u v _ (fun t => y^t))]
    apply lift_right
    intro w
    rw [mul_comm (eval2 c u v (fun m => powers m x) _)]
    exact h.2 z w x y
  have h₁ := mul_ne_zero ha hxy
  have h₂ := mul_ne_zero hb hxy
  rw [key a q] at h₁
  rw [key p b] at h₂
  have h₃ := mul_ne_zero (mul_ne_zero_iff.mp h₁).1 (mul_ne_zero_iff.mp h₂).2
  rw [← key a b] at h₃
  exact (mul_ne_zero_iff.mp h₃).1

end Bounds.Roth
