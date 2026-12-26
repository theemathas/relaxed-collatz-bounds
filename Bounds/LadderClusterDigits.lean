import Bounds.RatioFactor
import Mathlib.Data.Fintype.Pigeonhole

/-! Polynomial digit boxes with exact coordinated height bounds. -/

namespace Bounds.Ratio
open Polynomial Finset

namespace Box
variable {d H : ℕ}

def digit (v : Fin (d+1) → Fin (2^H)) (i : ℕ) : ℕ :=
  if h : i < d+1 then (v ⟨i,h⟩).val else 0

theorem digit_lt (v : Fin (d+1) → Fin (2^H)) (i : ℕ) :
    digit v i < 2^H := by
  unfold digit
  split
  · exact Fin.isLt _
  · exact Nat.pow_pos (by decide)

noncomputable def poly (v : Fin (d+1) → Fin (2^H)) : ℤ[X] :=
  ∑ i ∈ range (d+1), monomial i (digit v i : ℤ)

theorem degree (v : Fin (d+1) → Fin (2^H)) : (poly v).natDegree ≤ d := by
  unfold poly
  apply natDegree_sum_le_of_forall_le
  exact fun i hi => (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hi))

theorem coeff (v : Fin (d+1) → Fin (2^H)) (i : ℕ) :
    (poly v).coeff i = (digit v i : ℤ) := by
  by_cases hi : i < d+1
  · unfold poly
    rw [finset_sum_coeff]
    simp [coeff_monomial,hi]
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (degree v) (by omega))]
  simp [digit,hi]

theorem small (v : Fin (d+1) → Fin (2^H)) : Small (poly v) H := by
  intro i
  rw [coeff,abs_of_nonneg (by positivity)]
  exact_mod_cast (digit_lt v i).le

theorem diff {v w : Fin (d+1) → Fin (2^H)} (h : v ≠ w) :
    poly v-poly w ≠ 0 ∧ (poly v-poly w).natDegree ≤ d ∧ Small (poly v-poly w) H := by
  refine ⟨?_,(natDegree_sub_le _ _).trans (max_le (degree v) (degree w)),?_⟩
  · intro he
    apply h
    funext i
    apply Fin.ext
    have he' := congrArg (fun p : ℤ[X] => p.coeff i) (sub_eq_zero.mp he)
    simpa [coeff,digit,i.isLt] using he'
  intro i
  rw [coeff_sub,coeff,coeff,abs_le]
  have hv : (digit v i:ℤ) < 2^H := by exact_mod_cast digit_lt v i
  have hw : (digit w i:ℤ) < 2^H := by exact_mod_cast digit_lt w i
  omega

end Box
end Bounds.Ratio
