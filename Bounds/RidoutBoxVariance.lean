import Bounds.RidoutBoxBasic
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The second moment of a weighted box sum by independent reflections. -/

noncomputable section
namespace Bounds.Ridout
open Finset

variable {n : ℕ} {d : Fin n → ℕ}

private def flip (d : Fin n → ℕ) (i : Fin n) (v : Box d) : Box d :=
  fun j => if j=i then (v j).rev else v j

private theorem flip_flip (d : Fin n → ℕ) (i : Fin n) :
    Function.Involutive (flip d i) := by
  intro v
  funext j
  by_cases h : j=i <;> simp [flip,h]

def center (a : Fin n → ℝ) (v : Box d) (i : Fin n) : ℝ :=
  ((↑(v i).val:ℝ)/d i - 1/2)*a i

def score (a : Fin n → ℝ) (v : Box d) : ℝ :=
  ∑ i, center a v i

private theorem flip_self (hd : ∀ i, 0 < d i) (a : Fin n → ℝ) (v : Box d)
    (i : Fin n) : center a (flip d i v) i = -center a v i := by
  have hp : (0:ℝ) < d i := by exact_mod_cast hd i
  have he : (v i).rev.val + (v i).val = d i := by
    rw [Fin.val_rev]
    have := (v i).isLt
    omega
  have hc : ((v i).rev.val:ℝ) + (v i).val = d i := by exact_mod_cast he
  simp only [center,flip,ite_true]
  field_simp
  nlinarith [congrArg (fun z => z*a i) hc]

private theorem flip_cross (hd : ∀ i, 0 < d i) (a : Fin n → ℝ) (i j : Fin n)
    (hne : j ≠ i) : ∑ v : Box d, center a v i * center a v j = 0 := by
  let f (v : Box d) := center a v i * center a v j
  have he : (∑ v, f v) = ∑ v, -f v := by
    apply Fintype.sum_equiv (⟨flip d i,flip d i,flip_flip d i,flip_flip d i⟩ : Box d ≃ Box d)
    intro v
    change f v = - f (flip d i v)
    have hj : center a (flip d i v) j = center a v j := by
      simp [center, flip, hne]
    unfold f
    rw [flip_self hd, hj, neg_mul, neg_neg]
  rw [sum_neg_distrib] at he
  change ∑ v, f v = 0
  linarith

private theorem center_square (hd : ∀ i, 0 < d i) {a : Fin n → ℝ}
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (i : Fin n) (v : Box d) :
    center a v i * center a v i ≤ 1 := by
  have hp : (0:ℝ) < d i := by exact_mod_cast hd i
  have h₁ : (0:ℝ) ≤ (v i).val / (d i:ℝ) := div_nonneg (Nat.cast_nonneg _) hp.le
  have h₂ : (v i).val / (d i:ℝ) ≤ 1 := by
    rw [div_le_iff₀ hp,one_mul]
    exact_mod_cast Nat.le_of_lt_succ (v i).isLt
  have ht : |center a v i| ≤ 1 := by
    rw [center,abs_mul,abs_of_nonneg (ha i).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ha i).2).trans
      (abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩)
  have := mul_le_mul ht ht (abs_nonneg _) (by norm_num)
  simpa only [← sq,sq_abs,one_pow] using this

theorem variance (hd : ∀ i, 0 < d i) {a : Fin n → ℝ}
    (ha : ∀ i, a i ∈ Set.Icc 0 1) :
    ∑ v : Box d, score a v ^ 2 ≤ n * (Fintype.card (Box d) : ℝ) := by
  have hh (i : Fin n) : ∑ v : Box d, center a v i * score a v ≤
      (Fintype.card (Box d) : ℝ) := by
    simp only [score,mul_sum]
    rw [sum_comm, sum_eq_single i]
    · exact (sum_le_sum (fun v _ => center_square hd ha i v)).trans (by simp)
    · exact fun j _ h => flip_cross hd a i j h
    · simp
  simp only [sq, score, sum_mul]
  rw [sum_comm]
  exact (sum_le_sum (fun i _ => hh i)).trans (by simp)

theorem atypical (hd : ∀ i, 0 < d i) {a : Fin n → ℝ}
    (ha : ∀ i, a i ∈ Set.Icc 0 1) {ε : ℝ} (he : 0 < ε) (hn : 10 ≤ ε^2*n)
    (V : Finset (Box d)) (hv : ∀ v ∈ V, ε*n ≤ |score a v|) :
    10 * V.card ≤ Fintype.card (Box d) := by
  have hp : 0 < (n:ℝ) := by
    refine lt_of_le_of_ne (Nat.cast_nonneg _) ?_
    intro h
    rw [←h,mul_zero] at hn
    norm_num at hn
  have hu : (V.card:ℝ)*(ε*n)^2 ≤ n * (Fintype.card (Box d):ℝ) := by
    calc
      _ = ∑ _ ∈ V, (ε*n)^2 := by simp
      _ ≤ ∑ v ∈ V, score a v ^ 2 := by
        apply sum_le_sum
        intro v h
        rw [← sq_abs (score a v)]
        exact pow_le_pow_left₀ (mul_nonneg he.le hp.le) (hv v h) _
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => sq_nonneg _)).trans (variance hd ha)
  have hx : 10 * (V.card:ℝ) ≤ Fintype.card (Box d) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hu,mul_le_mul_of_nonneg_right hn
      (mul_nonneg hp.le (Nat.cast_nonneg V.card))]
  exact_mod_cast hx

end Bounds.Ridout
