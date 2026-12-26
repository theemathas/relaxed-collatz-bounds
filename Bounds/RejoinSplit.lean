import Bounds.RejoinFee
import Bounds.RejoinLevels

/-! Estimate the lower-cost deviation across a split when the
prefix optimum admits a bounded-error comparison. -/
noncomputable section
namespace Bounds.Rejoin
open Finset Density BasinMean Speed
open scoped Classical

def term (E i m d s x : ℕ) : ℝ :=
  max (gap s-inc i s d x) 0 + fee E (i+s) (m-s) (d+2^i*x) 0

lemma term_nn (E i m d s x : ℕ) : 0 ≤ term E i m d s x :=
  add_nonneg (le_max_right ..) (fee_nn ..)

variable {i m d s x E : ℕ}

lemma deficiency (hs : s ≤ m) (h : ready (d+2^i*x) i m s E) :
    gap m - inc i m d x ≤ term E i m d s x := by
  let X := d+2^i*x
  have he : i+s+(m-s)=i+m := by omega
  have hh : BasinMean.count (i+s) (m-s) X 0 = best (i+m) X - best (i+s) X := by
    simp [BasinMean.count,he]
  have ht : Gate (m-s) (BasinMean.count (i+s) (m-s) X 0) (atX (i+s) X 0) E := by
    rw [hh,atX,Nat.mul_zero,Nat.add_zero]
    exact h
  unfold term
  rw [fee,if_pos ht]
  have hi : inc i m d x = inc i s d x + inc (i+s) (m-s) X 0 := by
    have h₁ := score_add i m d x
    have h₂ := score_add i s d x
    have h₃ := score_add (i+s) (m-s) X 0
    rw [he,Nat.mul_zero,Nat.add_zero] at h₃
    unfold X at *
    linarith only [h₁,h₂,h₃]
  have hb := subadd s (m-s)
  rw [Nat.add_sub_of_le hs] at hb
  apply le_trans _ (add_le_add (le_max_left ..) (le_max_left ..))
  change _ ≤ _ + (gap (m-s)-inc (i+s) (m-s) X 0)
  linarith only [hb,hi]

lemma fee_shift (E i n d x : ℕ) : fee E i n (d+2^i*x) 0 = fee E i n d x := by
  simp only [fee,atX,inc,BasinMean.count,Nat.mul_zero,Nat.add_zero,best_shift]

lemma term_avg (hs : s ≤ m) (E i d : ℕ) :
    avg m (term E i m d s) ≤ avg s (fun x => max (gap s-inc i s d x) 0) +
      price E * loss (m-s) := by
  have hu : avg m (term E i m d s) =
      avg s (fun u => avg (m-s) (fun v => term E i m d s (u+2^s*v))) := by
    rw [←avg_split,Nat.add_sub_of_le hs]
  rw [hu,←avg_const s (price E*loss (m-s)),←avg_plus]
  apply avg_mono
  intro u
  have h (v : ℕ) : term E i m d s (u+2^s*v) =
      max (gap s-inc i s d u) 0 + fee E (i+s) (m-s) (d+2^i*u) v := by
    unfold term inc BasinMean.count
    rw [show d+2^i*(u+2^s*v) = d+2^i*u+2^(i+s)*v by rw [pow_add]; ring,fee_shift]
    simp only [best_shift]
  simp only [h,avg_plus,avg_const]
  exact add_le_add_right (fee_avg ..) _

end Bounds.Rejoin
