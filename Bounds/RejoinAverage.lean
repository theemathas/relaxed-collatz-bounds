import Bounds.RejoinPoint
import Bounds.LadderCrossSum
import Bounds.BasinAveraged

/-! Uniform lower control over conditional means via the family
of bounded-error cuts. -/
noncomputable section
namespace Bounds.Rejoin
open Finset Density BasinMean Filter
open scoped Classical

variable {E i m d a x Q : ℕ} {U V : ℝ}

lemma total_bound (ha : a ≤ m)
    (hu : ∀ s ≤ a, avg s (fun x => max (gap s-inc i s d x) 0) ≤ U)
    (hv : ∀ s ≤ a, loss (m-s) ≤ V) (E : ℕ) :
    avg m (Total E i m d a) ≤ ((a:ℝ)+1)*(U+price E*V) := by
  have he : avg m (Total E i m d a) =
      ∑ s ∈ range (a+1), avg m (fun x => term E i m d s x) := by
    unfold Total avg
    rw [sum_comm]
    simp_rw [div_eq_mul_inv,sum_mul]
  rw [he]
  have hp : 0 ≤ price E := zero_le_one.trans (price_ge E)
  apply le_trans (b:=∑ _s ∈ range (a+1), (U+price E*V))
  · refine Finset.sum_le_sum fun s hs => ?_
    have hl : s ≤ a := Nat.le_of_lt_succ (mem_range.mp hs)
    exact (term_avg (hl.trans ha) E i d).trans (add_le_add (hu _ hl)
      (mul_le_mul_of_nonneg_left (hv _ hl) hp))
  simp [mul_add]

lemma mul_avg (m : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    avg m (fun x => c*f x) = c * avg m f := by
  unfold avg
  rw [←mul_sum,mul_div_assoc]

theorem averaged : Averaged := by
  intro Q hQ
  obtain ⟨E,h⟩ := estimate crossings Q hQ
  refine ⟨10000*price E,by linarith only [price_ge E],?_⟩
  filter_upwards [h,error_bound Q hQ] with m hm he
  intro i d hd U V hu hv
  have hu' := total_bound (Nat.div_le_self m Q) hu hv E
  have hw := avg_mono m (hm i d)
  rw [mul_avg,avg_sub,avg_const,avg_plus,mul_avg,mul_avg] at hw
  apply le_of_mul_le_mul_left _ (show 0 < (↑(m/Q:ℕ):ℝ)+1 by positivity)
  linarith only [hw,hu',mul_le_mul_of_nonneg_left (he i d hd)
    (show 0 ≤ (↑(m/Q:ℕ):ℝ)+1 by positivity)]

#print axioms averaged
end Bounds.Rejoin
