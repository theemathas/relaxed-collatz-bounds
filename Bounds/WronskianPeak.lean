import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Find a scale at which one coefficient dominates. Among n+2 even
tilts two have the same maximizing index. Any strictly intermediate
integer tilt then gives at least one full power of separation. -/

noncomputable section
namespace Bounds.Peak
open Polynomial Finset

variable {n i j a b r : ℕ} {Q : ℝ} {f g : ℂ[X]}

def score (n : ℕ) (Q : ℝ) (r : ℕ) (f : ℂ[X]) (i : ℕ) :=
  ‖f.coeff i‖ * Q^(r*(n-i))

structure Top (n : ℕ) (Q : ℝ) (r : ℕ) (f : ℂ[X]) (i : ℕ) : Prop where
  bound : i ≤ n
  high : ∀ j ≤ n, score n Q r f j ≤ score n Q r f i

structure Dominant (n : ℕ) (Q : ℝ) (r : ℕ) (f : ℂ[X]) (i : ℕ) : Prop extends Top n Q r f i where
  gap : ∀ j ≤ n, j ≠ i → Q*score n Q r f j ≤ score n Q r f i

theorem top (n : ℕ) (Q : ℝ) (r : ℕ) (f : ℂ[X]) : ∃ i, Top n Q r f i := by
  obtain ⟨i,hi,h⟩ := exists_max_image (range (n+1)) (score n Q r f)
    ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩
  exact ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),fun j hj => h j (mem_range.mpr (by omega))⟩

theorem same_top (n : ℕ) (Q : ℝ) (f : ℂ[X]) :
    ∃ a b i, a < b ∧ b ≤ n+1 ∧ Top n Q (2*a) f i ∧ Top n Q (2*b) f i := by
  choose p hp using fun k => top n Q (2*k) f
  have hm : Set.MapsTo p (↑(range (n+2))) (↑(range (n+1))) :=
    fun k _ => mem_range.mpr (Nat.lt_succ_of_le (hp k).bound)
  obtain ⟨a,ha,b,hb,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : #(range (n+1)) < #(range (n+2))) hm
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨a,b,p a,h,Nat.le_of_lt_succ (mem_range.mp hb),hp a,by rw [he]; exact hp b⟩
  exact ⟨b,a,p a,h,Nat.le_of_lt_succ (mem_range.mp ha),by rw [he]; exact hp b,hp a⟩

theorem shift (hQ : 1 ≤ Q) (ha : Top n Q a f i) (hj : j ≤ n)
    (h : 1+r*(n-j)+a*(n-i) ≤ a*(n-j)+r*(n-i)) :
    Q*score n Q r f j ≤ score n Q r f i := by
  have hQ' : 0 < Q := zero_lt_one.trans_le hQ
  apply le_of_mul_le_mul_right _ (show 0 < Q^(a*(n-i)) by positivity)
  have ht := mul_le_mul_of_nonneg_right (ha.high j hj)
    (show 0 ≤ Q^(r*(n-i)) by positivity)
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ h) (norm_nonneg (f.coeff j))
  unfold score at ht ⊢
  simp only [pow_add,pow_one] at hu
  linarith only [hu,ht]

theorem cross_gap {x y u v : ℕ} (h : x+1 ≤ y) (h' : u+1 ≤ v) :
    1+x*v+y*u ≤ x*u+y*v := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h'
  nlinarith

theorem dominant (n : ℕ) (hQ : 1 ≤ Q) (f : ℂ[X]) :
    ∃ r i, r ≤ 2*(n+1) ∧ Dominant n Q r f i := by
  obtain ⟨a,b,i,h,hb,ha,hb'⟩ := same_top n Q f
  let r := 2*a+1
  have hr : 2*a < r ∧ r < 2*b := by unfold r; omega
  have hi := ha.bound
  have hg (j : ℕ) (hj : j ≤ n) (hne : j ≠ i) :
      Q*score n Q r f j ≤ score n Q r f i := by
    rcases lt_or_gt_of_ne hne with h'|h'
    · apply shift hQ hb' hj
      rw [add_comm (2*b*_)]
      exact cross_gap hr.2 (by omega : n-i+1 ≤ n-j)
    apply shift hQ ha hj
    rw [add_right_comm]
    exact cross_gap hr.1 (by omega : n-j+1 ≤ n-i)
  refine ⟨r,i,by omega,⟨⟨hi,?_⟩,hg⟩⟩
  intro j hj
  by_cases he : j = i
  · exact he ▸ le_rfl
  have h₁ : 0 ≤ score n Q r f j := by
    have : 0 < Q := zero_lt_one.trans_le hQ
    unfold score
    positivity
  exact (le_mul_of_one_le_left h₁ hQ).trans (hg j hj he)

theorem Top.lower (hi : Top n Q r f i) (hQ : 1 ≤ Q) (hf : f.natDegree ≤ n)
    (hF : ∃ k, 1/2 ≤ ‖f.coeff k‖) :
    1/2 ≤ ‖f.coeff i‖*Q^(r*n) := by
  obtain ⟨k,hk⟩ := hF
  have h : k ≤ n := by
    by_contra! hu
    rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt hu),norm_zero] at hk
    norm_num at hk
  apply le_trans hk
  apply le_trans _ ((hi.high k h).trans _)
  · exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hQ)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) (norm_nonneg _)

end Bounds.Peak
