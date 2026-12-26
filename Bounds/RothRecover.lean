import Bounds.RothColumn
import Bounds.RothConvolution

/-! A small nonzero derivative of the determinant gives one of the
original polynomial. Track every column's order before selecting it. -/
noncomputable section
namespace Bounds.Roth
open Finset Ridout
open scoped Classical

variable {n r : ℕ} {d : Fin (n+1) → ℕ} {ε δ : ℝ}

def exps (v : Box d) (i : Fin (n+1)) : ℕ := (v i).val

def jet (c : Box d → ℤ) (j : Fin r → Fin n → ℕ) (h : Fin (n+1) → ℕ)
    (x : Fin (n+1) → ℚ) : ℚ :=
  ∑ t : Term d r, (coeff c j t:ℚ) * mon (∑ k, exps (t.2 k)) h x

private lemma decompose {ι : Type} [Fintype ι] (m j : ι → ℕ) (x : ι → ℚ) :
    mon m j x = powers m x * bin m j := by rw [mon,prod_mul_distrib,mul_comm]; rfl

private lemma multiply (v : Fin r → Box d) (x : Fin (n+1) → ℚ) :
    powers (∑ k, exps (v k)) x = ∏ k, powers (exps (v k)) x := by
  simp only [powers,sum_apply,← Finset.prod_pow_eq_pow_sum]
  exact prod_comm

variable {c : Box d → ℤ} {j : Fin r → Fin n → ℕ} {h : Fin (n+1) → ℕ}
  {x : Fin (n+1) → ℚ}

private lemma assign (hh : jet c j h x ≠ 0) :
    ∃ σ : Equiv.Perm (Fin r), ∃ p : Fin r → Fin (n+1) → ℕ,
      (∀ i, (∑ k, p k i) ≤ h i) ∧ ∀ k,
      ∃ a : Fin (n+1) → ℕ, (∀ i, a i ≤ order j σ k i + p k i) ∧ value c a x ≠ 0 := by
  rw [jet,Fintype.sum_prod_type] at hh
  obtain ⟨σ,_,hσ⟩ := exists_ne_zero_of_sum_ne_zero hh
  let b (k : Fin r) (v : Box d) :=
    (c v:ℚ) * powers (exps v) x * bin (exps v) (order j σ k)
  have hb : (∑ f : Fin r → Box d,
      (∏ k, b k (f k)) * bin (∑ k, exps (f k)) h) ≠ 0 := by
    intro hz
    apply hσ
    refine Eq.trans ?_ ((congrArg ((↑(Equiv.Perm.sign σ : ℤ):ℚ) * ·) hz).trans (mul_zero _))
    rw [mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [decompose,multiply]
    simp only [coeff,b,Int.cast_mul,Int.cast_prod,Int.cast_natCast,bin,prod_mul_distrib,exps]
    ring
  obtain ⟨p,hp,hp'⟩ := distribute b exps h hb
  refine ⟨σ,p,hp,fun k => ?_⟩
  obtain ⟨a,ha,ha'⟩ := reduce_bin (c:=fun v => (c v:ℚ)*powers (exps v) x)
    (m:=exps) (k:=order j σ k) (l:=p k) (hp' k)
  exact ⟨a,ha,by simpa only [value,decompose,exps,mul_assoc] using ha'⟩

theorem recover (hd : ∀ i, 0 < d i) (hr : 0 < r) (hr' : r ≤ d (Fin.last n)+1)
    (he : 0 < ε) (he' : ε ≤ 1) (hδ : (n+1:ℝ)*δ < ε^2/4)
    (ht : ∀ i : Fin n, (d (Fin.last n):ℝ) ≤ ε*d i.castSucc)
    (hj : ∀ k i, j k i < r) (hh : jet c j h x ≠ 0)
    (hh' : ∀ i, (h i:ℝ) ≤ δ*r*d i) :
    ∃ a : Fin (n+1) → ℕ, (∀ i, (a i:ℝ) ≤ 2*ε*d i) ∧ value c a x ≠ 0 := by
  obtain ⟨σ,p,hp,hp'⟩ := assign hh
  obtain ⟨k,hk⟩ := select hd hr hr' he he' hδ ht hj σ p (fun i =>
    le_trans (by exact_mod_cast hp i) (hh' i))
  obtain ⟨a,ha,ha'⟩ := hp' k
  exact ⟨a,fun i => le_trans (by exact_mod_cast ha i) (hk i),ha'⟩

end Bounds.Roth
