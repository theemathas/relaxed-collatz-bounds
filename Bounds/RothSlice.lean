import Bounds.RothRead
import Bounds.RothInterface

/-! Select nonzero integral slices of each block of variables. -/
noncomputable section
namespace Bounds.Roth
open Finset Ridout
open scoped Classical

variable {U I J : Type} [Fintype U] [Fintype I] [Fintype J]

def table (c : U → ℤ) (u : U → I) (v : U → J) (a : I) (b : J) :=
  ∑ t, if u t = a ∧ v t = b then c t else 0

omit [Fintype I] [Fintype J] in
theorem table_small (c : U → ℤ) (u : U → I) (v : U → J) (a : I) (b : J) :
    |(table c u v a b:ℝ)| ≤ ∑ t, |(c t:ℝ)| := by
  rw [table,Int.cast_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro t _
  split <;> simp

theorem table_apply (c : U → ℤ) (u : U → I) (v : U → J) (f : I → ℚ) (g : J → ℚ) :
    (∑ a, ∑ b, (table c u v a b:ℚ) * f a * g b) =
      ∑ t, (c t:ℚ) * f (u t) * g (v t) := by
  simp only [table,Int.cast_sum,Finset.sum_mul]
  simp_rw [sum_comm (γ:=J) (α:=U)]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp [ite_and,ite_mul]

variable {n : ℕ} {d : Fin n → ℕ} {D : ℕ} {c : U → ℤ}
  {u : U → Fin n → ℕ} {v : U → ℕ}
  {H : ℝ}

theorem slices (hu : ∀ t i, u t i ≤ d i) (hv : ∀ t, v t ≤ D)
    (hc : (∑ t, |(c t:ℝ)|) ≤ H) (hs : separated c u v) :
    ∃ (f : Box d → ℤ) (g : Fin (D+1) → ℤ), f ≠ 0 ∧ g ≠ 0 ∧
    (∀ a, |(f a:ℝ)| ≤ H) ∧ (∀ b, |(g b:ℝ)| ≤ H) ∧
    ∀ (w : Fin n → ℕ → ℚ) (q : ℕ → ℚ),
    (∑ a, (f a:ℚ) * ∏ i, w i (a i).val) ≠ 0 →
    (∑ b, (g b:ℚ) * q b.val) ≠ 0 →
    eval2 c u v (fun m => ∏ i, w i (m i)) q ≠ 0 := by
  let l (t : U) : Box d := fun i => ⟨_,Nat.lt_succ_of_le (hu t i)⟩
  let r (t : U) : Fin (D+1) := ⟨_,Nat.lt_succ_of_le (hv t)⟩
  let M := table c l r
  have rep (w : Fin n → ℕ → ℚ) (q : ℕ → ℚ) :
      eval2 c u v (fun m => ∏ i, w i (m i)) q =
      ∑ a, ∑ b, (M a b:ℚ) * (∏ i, w i (a i).val) * q b.val :=
    (table_apply c l r (fun a => ∏ i, w i (a i).val) (fun b => q b.val)).symm
  obtain ⟨x,y,hn⟩ := hs.1
  unfold at2 powers at hn
  rw [rep (fun i k => x i^k)] at hn
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero ha
  have hm : M a b ≠ 0 := by intro h; simp [h] at hb
  refine ⟨fun a => M a b,M a,fun h => hm (congrFun h a),fun h => hm (congrFun h b),
    fun a => (table_small ..).trans hc,fun b => (table_small ..).trans hc,?_⟩
  intro w q hw hq
  let p := fun i k => if (a i).val = k then (1:ℚ) else 0
  let z := fun k => if b.val = k then (1:ℚ) else 0
  apply cross hs w p q z
  · rw [rep]
    convert hw using 1
    refine sum_congr rfl fun e _ => ?_
    rw [sum_eq_single b]
    · simp [z]
    · intro a' _ h
      simp [z,show b.val ≠ a'.val from fun h' => h (Fin.ext h'.symm)]
    simp
  · rw [rep,sum_eq_single a]
    · simpa [p] using hq
    · intro e _ he
      obtain ⟨i,hi⟩ : ∃ i, (a i).val ≠ (e i).val := by
        by_contra! h
        exact he (funext fun i => Fin.ext (h i).symm)
      rw [prod_eq_zero (mem_univ i) (by simp [p,hi])]
      simp
    simp

end Bounds.Roth
