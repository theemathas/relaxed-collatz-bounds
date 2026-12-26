import Bounds.LadderRoth
import Bounds.LadderRothSize

/-! Expand the separated determinant into the integer monomial
array used in the index induction. -/

noncomputable section
namespace Bounds.Roth
open Finset Matrix Ridout
open scoped Classical

variable {n r : ℕ} {d : Fin (n+1) → ℕ}

private abbrev front (d : Fin (n+1) → ℕ) := Box (fun i : Fin n => d i.castSucc)

private def block (c : Box d → ℤ) (a : front d)
    (b : Fin (d (Fin.last n)+1)) : ℚ :=
  (c (Fin.snoc (α:=fun i => Fin (d i+1)) a b) : ℚ)

private def piece (c : Box d → ℤ) (j : Fin r → Fin n → ℕ)
    (σ : Equiv.Perm (Fin r)) (k : Fin r) (x : Fin n → ℚ) (y : ℚ)
    (v : Box d) : ℚ :=
  ((c v:ℚ) * ∏ i, (Nat.choose (v i).val (order j σ k i):ℚ)) *
    (∏ i : Fin n, x i ^ (v i.castSucc).val) * y^(v (Fin.last n)).val

private theorem entry (c : Box d → ℤ) (j : Fin r → Fin n → ℕ)
    (σ : Equiv.Perm (Fin r)) (k : Fin r) (x : Fin n → ℚ) (y : ℚ) :
    (∑ a : front d, ∑ b : Fin (d (Fin.last n)+1),
      block c a b * mon (fun i => (a i).val) (j (σ k)) x *
      (Nat.choose b.val k.val:ℚ) * y^b.val) =
    ∑ v, piece c j σ k x y v := by
  rw [sum_comm]
  rw [← Fintype.sum_prod_type' (fun b a => block c a b *
    mon (fun i => (a i).val) (j (σ k)) x * (Nat.choose b.val k.val:ℚ) * y^b.val)]
  apply Fintype.sum_equiv (Fin.snocEquiv (fun i => Fin (d i+1)))
  rintro ⟨b,a⟩
  unfold piece
  rw [Fin.prod_univ_castSucc]
  simp only [block,mon,order,Fin.snocEquiv,Equiv.coe_fn_mk,Fin.snoc_castSucc,
    Fin.snoc_last,prod_mul_distrib]
  ring

private theorem combine (c : Box d → ℤ) (j : Fin r → Fin n → ℕ)
    (σ : Equiv.Perm (Fin r)) (x : Fin n → ℚ) (y : ℚ)
    (f : Fin r → Box d) :
    ((Equiv.Perm.sign σ:ℤ):ℚ) * (∏ k, piece c j σ k x y (f k)) =
      (coeff c j (σ,f):ℚ) * powers (first (σ,f)) x * y^(last (σ,f)) := by
  have he :
      (∏ k, ∏ i : Fin n, x i^(f k i.castSucc).val) = powers (first (σ,f)) x := by
    rw [prod_comm]
    simp only [powers,first,prod_pow_eq_pow_sum]
  unfold piece
  rw [prod_mul_distrib,prod_mul_distrib,he,prod_pow_eq_pow_sum]
  simp only [coeff,Int.cast_mul,Int.cast_prod,Int.cast_natCast,last,prod_mul_distrib]
  ring

private theorem formula (c : Box d → ℤ) (j : Fin r → Fin n → ℕ)
    (x : Fin n → ℚ) (y : ℚ) :
    wr (block c) (fun a i => (a i).val) Fin.val j x y =
      at2 (coeff c j) first last x y := by
  unfold wr at2 eval2
  rw [Matrix.det_apply',Fintype.sum_prod_type]
  apply sum_congr rfl
  intro σ _
  simp only [Matrix.of_apply,entry]
  rw [Fintype.prod_sum,Finset.mul_sum]
  exact sum_congr rfl fun f _ => combine c j σ x y f

private theorem block_ne {c : Box d → ℤ} (hc : c ≠ 0) : block c ≠ 0 := by
  intro h
  apply hc
  funext v
  obtain ⟨⟨b,a⟩,rfl⟩ := (Fin.snocEquiv (fun i => Fin (d i+1))).surjective v
  have he := congrFun (congrFun h a) b
  simpa [block,Fin.snocEquiv] using he

theorem expansion : Expansion := by
  intro n d c H hc hh
  have hu : Function.Injective (fun (a : front d) i => (a i).val) := fun _ _ h =>
    funext fun i => Fin.ext (congrFun h i)
  obtain ⟨r,hr,hr',j,hj,hx,h'⟩ :=
    splits (Fin n) (front d) (Fin (d (Fin.last n)+1))
      (block c) _ Fin.val (block_ne hc) hu Fin.val_injective
  rw [Fintype.card_fin] at hr'
  simp only [formula] at hx h'
  exact ⟨r,hr,hr',j,hj,⟨hx,h'⟩,coeff_bound hh hr' j⟩

#print axioms expansion

end Bounds.Roth
