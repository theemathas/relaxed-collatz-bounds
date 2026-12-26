import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith

/-! Uniform multiplicity bound away from a finite exceptional set
for all nonzero rational linear combinations of a fixed family.
Use Euler differentiation to read the jets as power moments. -/

noncomputable section
namespace Bounds.Ridout
open Polynomial Finset

private def diff (f : ℚ[X]) := X * derivative f

private lemma diff_add (f g : ℚ[X]) : diff (f+g) = diff f + diff g := by
  simp [diff,mul_add]

private lemma diff_sub (f g : ℚ[X]) : diff (f-g) = diff f - diff g := by
  simp [diff,mul_sub]

private lemma diff_mul (f g : ℚ[X]) : diff (f*g) = diff f*g + f*diff g := by
  rw [diff,derivative_mul,diff,diff]
  ring

private lemma diff_smul (c : ℚ) (f : ℚ[X]) : diff (c • f) = c • diff f := by
  simp [diff]

private def vanish (x : ℚ) (k : ℕ) (f : ℚ[X]) :=
  ∀ j < k, eval x (diff^[j] f) = 0

variable {x : ℚ} {k : ℕ} {f g : ℚ[X]}

private lemma vanish_zero : vanish x 0 f := fun _ h => False.elim (by omega)

private lemma step : vanish x (k+1) f ↔ eval x f = 0 ∧ vanish x k (diff f) := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),fun j hj => ?_⟩
    rw [← Function.iterate_succ_apply]
    exact h _ (by omega)
  · rintro ⟨h,h'⟩ (_|j) hj
    · exact h
    · rw [Function.iterate_succ_apply]
      exact h' j (by omega)

private lemma lower (h : vanish x (k+1) f) : vanish x k f :=
  fun i hi => h i (by omega)

private lemma vanish_add (hf : vanish x k f) (hg : vanish x k g) : vanish x k (f+g) := by
  induction k generalizing f g with
  | zero => exact vanish_zero
  | succ k ih =>
    rw [step] at hf hg ⊢
    rw [eval_add,hf.1,hg.1,zero_add,diff_add]
    exact ⟨rfl,ih hf.2 hg.2⟩

private lemma vanish_sub (hf : vanish x k f) (hg : vanish x k g) : vanish x k (f-g) := by
  induction k generalizing f g with
  | zero => exact vanish_zero
  | succ k ih =>
    rw [step] at hf hg ⊢
    rw [eval_sub,hf.1,hg.1,sub_zero,diff_sub]
    exact ⟨rfl,ih hf.2 hg.2⟩

private lemma vanish_mul (hf : vanish x k f) (g : ℚ[X]) : vanish x k (g*f) := by
  induction k generalizing f g with
  | zero => exact vanish_zero
  | succ k ih =>
    have h := lower hf
    rw [step] at hf ⊢
    rw [eval_mul,hf.1,mul_zero,diff_mul]
    exact ⟨rfl,vanish_add (ih h _) (ih hf.2 _)⟩

private lemma vanish_cancel (hf : vanish x k (g*f)) (hg : eval x g ≠ 0) : vanish x k f := by
  induction k generalizing f with
  | zero => exact vanish_zero
  | succ k ih =>
    have h := ih (lower hf)
    rw [step] at hf ⊢
    rw [eval_mul,diff_mul] at hf
    have hx := vanish_sub hf.2 (vanish_mul h (diff g))
    rw [add_sub_cancel_left] at hx
    exact ⟨(mul_eq_zero.mp hf.1).resolve_left hg,ih hx⟩

private lemma vanish_all (hx : x ≠ 0) (h : ∀ n, vanish x n f) : f = 0 := by
  suffices ∀ n, ∀ p : ℚ[X], p.natDegree ≤ n → (∀ k, vanish x k p) → p = 0 from
    this _ f le_rfl h
  intro n
  induction n with
  | zero =>
    intro p hp hv
    have he := (step.mp (hv 1)).1
    obtain ⟨c,rfl⟩ := natDegree_eq_zero.mp (by omega : p.natDegree = 0)
    simpa using congrArg C (by simpa using he : c = 0)
  | succ n ih =>
    intro p hp hv
    have hd : derivative p = 0 := by
      apply ih _ ((natDegree_derivative_le p).trans (by omega))
      intro k
      exact vanish_cancel (g := X) (step.mp (hv (k+1))).2 (by simpa using hx)
    have he := (step.mp (hv 1)).1
    obtain ⟨c,rfl⟩ := natDegree_eq_zero.mp (natDegree_eq_zero_of_derivative_eq_zero hd)
    simpa using congrArg C (by simpa using he : c = 0)

private def cross (g : ℚ[X]) : ℚ[X] →ₗ[ℚ] ℚ[X] where
  toFun f := g * diff f - diff g * f
  map_add' := by intros; rw [diff_add]; ring
  map_smul' := by intros; simp [diff_smul, smul_sub]

private lemma cross_self (g : ℚ[X]) : cross g g = 0 := by
  simp [cross,mul_comm]

private lemma cross_ne (hx : x ≠ 0) (hf : f ≠ 0) (hz : eval x f = 0)
    (hg : eval x g ≠ 0) : cross g f ≠ 0 := by
  intro h
  have he : g * diff f = diff g * f := sub_eq_zero.mp h
  apply hf
  apply vanish_all hx
  intro n
  induction n with
  | zero => exact vanish_zero
  | succ n ih =>
    apply step.mpr
    refine ⟨hz,vanish_cancel (g := g) ?_ hg⟩
    rw [he]
    exact vanish_mul ih _

private lemma jets {k : ℕ} (p : Fin k → ℚ[X]) :
    ∃ S : Finset ℚ, ∀ x ∉ S, ∀ c : Fin k → ℚ,
      (∑ i, c i • p i) ≠ 0 → ¬ vanish x k (∑ i, c i • p i) := by
  induction k with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    by_cases hp : ∀ i, p i = 0
    · exact ⟨∅,by simp [hp]⟩
    obtain ⟨j,hj⟩ := not_forall.mp hp
    obtain ⟨S,hS⟩ := ih (fun i => cross (p j) (p (j.succAbove i)))
    refine ⟨insert 0 (S ∪ (p j).roots.toFinset),?_⟩
    intro x hx c hc hv
    simp only [mem_insert,mem_union,Multiset.mem_toFinset,mem_roots hj,
      Polynomial.IsRoot,not_or] at hx
    have h := cross_ne hx.1 hc (step.mp hv).1 hx.2.2
    have he : cross (p j) (∑ i, c i • p i) =
        ∑ i, c (j.succAbove i) • cross (p j) (p (j.succAbove i)) := by
      rw [map_sum, Fin.sum_univ_succAbove _ j]
      simp [cross_self]
    rw [he] at h
    apply hS x hx.2.1 (fun i => c (j.succAbove i)) h
    rw [← he]
    exact vanish_sub (vanish_mul (step.mp hv).2 _) (vanish_mul (lower hv) _)

private lemma iter_sum {ι : Type} (u : Finset ι) (f : ι → ℚ[X]) (j : ℕ) :
    diff^[j] (∑ i ∈ u, f i) = ∑ i ∈ u, diff^[j] (f i) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply',ih]
    simp [diff,map_sum,mul_sum]

private lemma iter_smul (a : ℚ) (f : ℚ[X]) (j : ℕ) :
    diff^[j] (a • f) = a • diff^[j] f := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih,diff_smul,Function.iterate_succ_apply' diff j f]

private lemma iter_monomial (d : ℕ) (a : ℚ) (j : ℕ) :
    diff^[j] ((monomial d) a) = (monomial d) (a*(d:ℚ)^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,diff,derivative_monomial,X_mul_monomial,pow_succ,← mul_assoc]
    by_cases hd : d = 0
    · simp [hd]
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]

private lemma evaluate_moment (p : ℚ[X]) (j : ℕ) (x : ℚ) :
    eval x (diff^[j] p) = p.sum (fun d a => a * (d:ℚ)^j * x^d) := by
  conv_lhs => rw [← sum_monomial_eq p]
  simp [Polynomial.sum_def,iter_sum,eval_finset_sum,iter_monomial,eval_monomial]

/-- One finite exceptional set of rational points works simultaneously
for every nonzero member of the given linear system. -/
theorem uni {k : ℕ} (p : Fin k → ℚ[X]) :
    ∃ S : Finset ℚ, ∀ x ∉ S, ∀ c : Fin k → ℚ,
      (∑ i, c i • p i) ≠ 0 →
        ∃ j < k, (∑ i, c i * (p i).sum (fun d a => a * (d:ℚ)^j * x^d)) ≠ 0 := by
  obtain ⟨S,hS⟩ := jets p
  refine ⟨S,?_⟩
  intro x hx c hc
  by_contra! h
  apply hS x hx c hc
  intro j hj
  simp only [iter_sum,iter_smul,eval_finset_sum,eval_smul,smul_eq_mul,evaluate_moment]
  exact h j hj

theorem uni_fintype {ι : Type} [Fintype ι] (p : ι → ℚ[X]) :
    ∃ S : Finset ℚ, ∀ x ∉ S, ∀ c : ι → ℚ,
      (∑ i, c i • p i) ≠ 0 →
        ∃ j < Fintype.card ι,
          (∑ i, c i * (p i).sum (fun d a => a * (d:ℚ)^j * x^d)) ≠ 0 := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨S,hS⟩ := uni (fun i => p (e i))
  refine ⟨S,?_⟩
  intro x hx c hc
  have h : (∑ i, c (e i) • p (e i)) ≠ 0 := by
    rw [e.sum_comp (fun i => c i • p i)]
    exact hc
  obtain ⟨j,hj,he⟩ := hS x hx (fun i => c (e i)) h
  refine ⟨j,hj,?_⟩
  rw [← e.sum_comp (fun i => c i * (p i).sum (fun d a => a * (d:ℚ)^j * x^d))]
  exact he

end Bounds.Ridout
