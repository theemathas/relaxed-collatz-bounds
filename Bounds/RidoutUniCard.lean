import Bounds.RidoutUni
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! A quantitative form of the exceptional-set estimate. Use a
subfamily forming a basis and the determinant of its Euler jets.
Every bad rational point is a root of this single polynomial. -/

noncomputable section
namespace Bounds.Ridout
open Polynomial Finset
open scoped Classical

namespace Uni

def jet (j : ℕ) : ℚ[X] →ₗ[ℚ] ℚ[X] where
  toFun p := p.sum fun d a => monomial d (a*(d:ℚ)^j)
  map_add' p q := sum_add_index _ _ _ (by simp) (by simp [add_mul])
  map_smul' c p := by
    dsimp
    rw [sum_smul_index _ _ _ (by simp)]
    simp [sum_def,Finset.smul_sum,mul_assoc,smul_eq_C_mul,C_mul_monomial]

lemma jet_degree (p : ℚ[X]) (j : ℕ) : (jet j p).natDegree ≤ p.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_monomial_le _).trans (le_natDegree_of_mem_supp _ hi)

lemma jet_apply (p : ℚ[X]) (j : ℕ) (x : ℚ) :
    eval x (jet j p) = p.sum (fun d a => a * (d:ℚ)^j * x^d) := by
  simp [jet,Polynomial.sum_def,eval_finset_sum,eval_monomial]

variable {ι : Type} [Fintype ι]

lemma jet_combo (p : ι → ℚ[X]) (j : ℕ) (x : ℚ) (c : ι → ℚ) :
    eval x (jet j (∑ i, c i • p i)) =
    ∑ i, c i * (p i).sum (fun d a => a * (d:ℚ)^j * x^d) := by
  simp only [map_sum,map_smul,eval_finset_sum,eval_smul,smul_eq_mul,jet_apply]

def table (p : ι → ℚ[X]) : Matrix ι ι ℚ[X] :=
  Matrix.of fun i j => jet ((Fintype.equivFin ι i).val) (p j)

lemma table_eval (p : ι → ℚ[X]) (x : ℚ) (c : ι → ℚ) (i : ι) :
    (((evalRingHom x).mapMatrix (table p)).mulVec c) i =
      eval x (jet (Fintype.equivFin ι i).val (∑ j, c j • p j)) := by
  rw [Matrix.mulVec,dotProduct,map_sum,eval_finset_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul,eval_smul,smul_eq_mul,mul_comm]
  rfl

variable [DecidableEq ι]

lemma table_nonzero {p : ι → ℚ[X]} (hp : LinearIndependent ℚ p) :
    (table p).det ≠ 0 := by
  obtain ⟨S,hS⟩ := uni_fintype p
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset S
  let A := (evalRingHom x).mapMatrix (table p)
  have inj : Function.Injective A.mulVec := by
    intro c d he
    have hz : (∑ i, (c-d) i • p i) = 0 := by
      by_contra hn
      obtain ⟨j,hj,ht⟩ := hS x hx (c-d) hn
      obtain ⟨i,hi⟩ := (Fintype.equivFin ι).surjective ⟨j,hj⟩
      have h : A.mulVec (c-d) = 0 := by rw [Matrix.mulVec_sub,he,sub_self]
      have h' := (table_eval p x (c-d) i).symm.trans (congrFun h i)
      rw [hi,jet_combo] at h'
      exact ht h'
    exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp hp _ hz))
  have h := ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp inj)).ne_zero
  unfold A at h
  rw [← RingHom.map_det] at h
  exact fun e => h (by rw [e,map_zero])

lemma table_degree {m : ℕ} {p : ι → ℚ[X]} (hp : ∀ i, (p i).natDegree ≤ m) :
    (table p).det.natDegree ≤ Fintype.card ι * m := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_smul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _ : ι, m := sum_le_sum fun i _ => (jet_degree _ _).trans (hp i)
    _ = _ := by simp

lemma table_detect {p : ι → ℚ[X]} (x : ℚ) (hx : eval x (table p).det ≠ 0)
    (c : ι → ℚ) (hn : (∑ i, c i • p i) ≠ 0) :
    ∃ j < Fintype.card ι, eval x (jet j (∑ i, c i • p i)) ≠ 0 := by
  let A := (evalRingHom x).mapMatrix (table p)
  have h : A.det ≠ 0 := by rw [show A.det = eval x (table p).det from
    (RingHom.map_det (evalRingHom x) (table p)).symm]; exact hx
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h))
  by_contra! hzero
  have he : A.mulVec c = 0 := by
    funext i
    exact (table_eval p x c i).trans (hzero _ (Fin.isLt _))
  have hz := hi (he.trans (Matrix.mulVec_zero _).symm)
  exact hn (by simp [hz])

end Uni

/-- The exceptional set can be taken to have at most `km` elements
for a family of `k` polynomials of degree at most `m`. -/
theorem uni_card {ι : Type} [Fintype ι] {m : ℕ} (p : ι → ℚ[X])
    (hm : ∀ i, (p i).natDegree ≤ m) :
    ∃ S : Finset ℚ, S.card ≤ Fintype.card ι * m ∧
      ∀ x ∉ S, ∀ c : ι → ℚ, (∑ i, c i • p i) ≠ 0 →
        ∃ j < Fintype.card ι,
          (∑ i, c i * (p i).sum (fun d a => a * (d:ℚ)^j * x^d)) ≠ 0 := by
  obtain ⟨κ,a,ha,hspan,hind⟩ := exists_linearIndependent' ℚ p
  letI := Fintype.ofInjective a ha
  let q := p ∘ a
  let f := (Uni.table q).det
  have hle := Fintype.card_le_of_injective a ha
  have hd : f.natDegree ≤ Fintype.card ι * m :=
    (Uni.table_degree (p := q) (fun i => hm _)).trans (Nat.mul_le_mul_right _ hle)
  have hf : f ≠ 0 := Uni.table_nonzero hind
  refine ⟨f.roots.toFinset,f.roots.toFinset_card_le.trans ((card_roots' _).trans hd),?_⟩
  intro x hx c hn
  have hx' : eval x f ≠ 0 := fun h =>
    hx (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr h))
  have hv : (∑ i, c i • p i) ∈ Submodule.span ℚ (Set.range q) := by
    rw [show Submodule.span ℚ (Set.range q) = _ from hspan]
    exact (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨c,rfl⟩
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hv
  obtain ⟨j,hj,he⟩ := Uni.table_detect (p := q) x hx' d (by rwa [hd])
  rw [hd,Uni.jet_combo] at he
  exact ⟨j,hj.trans_le hle,he⟩

end Bounds.Ridout
