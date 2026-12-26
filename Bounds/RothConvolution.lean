import Bounds.RothChoose
import Mathlib.Data.Nat.Choose.Vandermonde

/-! A nonzero jet of a product distributes its order over all factors. -/
noncomputable section
namespace Bounds.Roth
open Finset
open scoped Classical

variable {ι U V : Type} [Fintype ι] [Fintype U] [Fintype V]

private theorem expand (m n j : ι → ℕ) :
    bin (m+n) j =
    ∑ p ∈ Fintype.piFinset (fun i => antidiagonal (j i)),
      bin m (fun i => (p i).1) * bin n (fun i => (p i).2) := by
  simp only [bin,Pi.add_apply,Nat.add_choose_eq,Nat.cast_sum,Nat.cast_mul]
  rw [prod_univ_sum]
  exact sum_congr rfl fun _ _ => prod_mul_distrib

theorem split {m : U → ι → ℕ} {n : V → ι → ℕ}
    {c : U → ℚ} {d : V → ℚ} {j : ι → ℕ}
    (h : (∑ a, ∑ b, (c a * d b) * bin (m a+n b) j) ≠ 0) :
    ∃ l k : ι → ℕ, l+k=j ∧ (∑ a, c a * bin (m a) l) ≠ 0 ∧ (∑ b, d b * bin (n b) k) ≠ 0 := by
  let S := Fintype.piFinset (fun i => antidiagonal (j i))
  have hh : (∑ p ∈ S, (∑ a, c a * bin (m a) (fun i => (p i).1)) *
      (∑ b, d b * bin (n b) (fun i => (p i).2))) ≠ 0 := by
    convert h using 1
    simp only [expand,Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun p _ => ?_
    ring
  obtain ⟨p,hp,hp'⟩ := exists_ne_zero_of_sum_ne_zero hh
  refine ⟨fun i => (p i).1,fun i => (p i).2,?_,(mul_ne_zero_iff.mp hp').1,
    (mul_ne_zero_iff.mp hp').2⟩
  funext i
  exact mem_antidiagonal.mp (Fintype.mem_piFinset.mp hp i)

theorem distribute {r : ℕ} (c : Fin r → U → ℚ) (m : U → ι → ℕ) (j : ι → ℕ)
    (h : (∑ f : Fin r → U, (∏ i, c i (f i)) * bin (∑ i, m (f i)) j) ≠ 0) :
    ∃ p : Fin r → ι → ℕ, (∀ t, (∑ i, p i t) ≤ j t) ∧
      ∀ i, (∑ a, c i a * bin (m a) (p i)) ≠ 0 := by
  induction r generalizing j with
  | zero => exact ⟨0,by simp,fun i => Fin.elim0 i⟩
  | succ r ih =>
    let d (f : Fin r → U) := ∏ i, c i.succ (f i)
    let n (f : Fin r → U) := ∑ i, m (f i)
    have hh : (∑ a, ∑ b, (c 0 a * d b) * bin (m a+n b) j) ≠ 0 := by
      rw [← Fintype.sum_prod_type' (fun a b => (c 0 a * d b) * bin (m a+n b) j)]
      convert h using 1
      apply Fintype.sum_equiv (Fin.consEquiv (fun _ => U))
      intro f
      rw [Fin.prod_univ_succ,Fin.sum_univ_succ]
      simp [Fin.consEquiv,d,n]
    obtain ⟨l,k,hk,hl,hk'⟩ := split hh
    obtain ⟨p,hp,hp'⟩ := ih (fun i => c i.succ) k hk'
    refine ⟨Fin.cons l p,fun t => ?_,fun i => ?_⟩
    · rw [Fin.sum_univ_succ,← hk]
      simpa using Nat.add_le_add_left (hp t) (l t)
    · cases i using Fin.cases with
      | zero => simpa using hl
      | succ i => simpa using hp' i

end Bounds.Roth
