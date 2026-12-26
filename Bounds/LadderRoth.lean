import Bounds.LadderRothJet

/-! The generalized Wronskian for a two-block coefficient array.
Select pivot rows and then pivot columns, leaving a constant invertible
middle matrix between the two independent jet matrices. -/

noncomputable section
namespace Bounds.Roth
open Finset Matrix Module Submodule

variable {ι U V : Type} [Fintype ι] [Fintype U] [Fintype V]
    {r : ℕ} {c : U → V → ℚ} {w : U → ℕ} {v : V → ℕ}

private def cols (p : Pivot c w r) (b : V) (i : Fin r) : ℚ := c (p.pick i) b

omit [Fintype U] in
private theorem cols_rank (p : Pivot c w r) :
    finrank ℚ (span ℚ (Set.range (cols p))) = r := by
  let M := Matrix.of (fun i b => c (p.pick i) b)
  change finrank ℚ (span ℚ (Set.range M.col)) = r
  rw [←M.rank_eq_finrank_span_cols,M.rank_eq_finrank_span_row]
  have hi : LinearIndependent ℚ M.row := p.independent
  rw [finrank_span_eq_card hi,Fintype.card_fin]

private def middle (p : Pivot c w r) (q : Pivot (cols p) v r) :
    Matrix (Fin r) (Fin r) ℚ := Matrix.of fun i j => c (p.pick i) (q.pick j)

omit [Fintype U] [Fintype V] in
private theorem middle_ne (p : Pivot c w r) (q : Pivot (cols p) v r) :
    (middle p q).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp
    q.independent)).ne_zero

omit [Fintype U] [Fintype V] in
private theorem reduce (p : Pivot c w r) (q : Pivot (cols p) v r) :
    Matrix.of c = Matrix.of p.coeff * (middle p q * (Matrix.of q.coeff)ᵀ) := by
  have h : middle p q * (Matrix.of q.coeff)ᵀ = Matrix.of fun i b => c (p.pick i) b := by
    ext i b
    have he := congrFun (q.expand b) i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,cols] at he
    simp only [Matrix.mul_apply,middle,Matrix.of_apply,Matrix.transpose_apply]
    exact (sum_congr rfl (fun j _ => mul_comm _ _)).trans he
  rw [h]
  ext a b
  have he := congrFun (p.expand a) b
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  exact he.symm

private def left (u : U → ι → ℕ) (j : Fin r → ι → ℕ) (x : ι → ℚ) :
    Matrix (Fin r) U ℚ := Matrix.of (fun k a => mon (u a) (j k) x)

private def right (v : V → ℕ) (y : ℚ) :
    Matrix (Fin r) V ℚ := Matrix.of (fun k b => (Nat.choose (v b) k.val:ℚ)*y^(v b))

private theorem factor (p : Pivot c w r) (q : Pivot (cols p) v r)
    (u : U → ι → ℕ) (j : Fin r → ι → ℕ) (x : ι → ℚ) (y : ℚ) :
    wr c u v j x y =
      (left u j x * Matrix.of p.coeff).det * (middle p q).det *
        (right v y * Matrix.of q.coeff).det := by
  have hw : wr c u v j x y =
      (left u j x * (Matrix.of c * (right (r:=r) v y)ᵀ)).det := by
    unfold wr
    congr 1
    ext k l
    simp only [Matrix.mul_apply,left,right,Matrix.of_apply,Matrix.transpose_apply,
      Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring
  rw [hw,reduce p q]
  have hm :
      left u j x * (Matrix.of p.coeff * (middle p q * (Matrix.of q.coeff)ᵀ) *
        (right (r:=r) v y)ᵀ) =
      (left u j x * Matrix.of p.coeff) * middle p q *
        (right v y * Matrix.of q.coeff)ᵀ := by
    simp only [Matrix.transpose_mul,Matrix.mul_assoc]
  rw [hm,Matrix.det_mul,Matrix.det_mul,det_transpose]

theorem splits (ι U V : Type) [Fintype ι] [Fintype U] [Fintype V] : Splits ι U V := by
  classical
  intro c u v hc hu hv
  obtain ⟨w,hw⟩ := weights hu
  obtain ⟨r,⟨p⟩⟩ := pivot c hw
  have hr : 0 < r := by
    by_contra! h
    have : r = 0 := by omega
    subst r
    apply hc
    funext a
    simpa using (p.expand a).symm
  have hr' := p.independent.fintype_card_le_finrank
  rw [Fintype.card_fin,finrank_pi] at hr'
  obtain ⟨q⟩ := pivot_rank (cols p) hv (cols_rank p)
  obtain ⟨j,hj,x,hx⟩ := p.multi_jet hu hw
  obtain ⟨y,hy⟩ := q.single_jet hv
  refine ⟨r,hr,hr',j,hj,⟨x,y,?_⟩,?_⟩
  · rw [factor p q]
    exact mul_ne_zero (mul_ne_zero hx (middle_ne p q)) hy
  · intro x y z t
    simp only [factor p q]
    ring

#print axioms splits

end Bounds.Roth
