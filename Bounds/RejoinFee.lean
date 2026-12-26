import Bounds.RejoinPolynomial
import Bounds.BasinMeanMoments

/-! Bounded-displacement windows at an intermediate split can be
estimated conditionally on all the bits already read. -/
noncomputable section
namespace Bounds.Rejoin
open Finset Density BasinMean
open scoped Classical

variable {i m d s E n t : ℕ} {X : ℚ}

lemma Gate.mono {u F : ℕ} (h : Gate n t X E) (ht : t ≤ u) (he : E ≤ F) :
    Gate n u X F := by
  obtain ⟨k,p,y,hk,hp,a,b,c,l,hy,hb⟩ := h
  exact ⟨k,p,y,hk,hp.trans ht,a,b,c,l.trans (add_le_add_right (by exact_mod_cast he) _),
    hy,hb.trans (by omega)⟩

def fee (E i n d x : ℕ) : ℝ :=
  if Gate n (BasinMean.count i n d x) (atX i d x) E then
    max (gap n - inc i n d x) 0 else 0

lemma fee_nn (E i n d x : ℕ) : 0 ≤ fee E i n d x := by
  unfold fee
  split <;> simp

private theorem layer (f : ℕ → ℝ) (n a : ℕ) (ha : a ≤ n) :
    f a = f n + ∑ t ∈ range n, (if a ≤ t then (1:ℝ) else 0)*(f t-f (t+1)) := by
  induction n with
  | zero => simp [show a=0 by omega]
  | succ n ih =>
    rw [sum_range_succ]
    rcases le_or_gt a n with h|h
    · rw [if_pos h]
      linarith only [ih h]
    have he : ∀ t ∈ range n, ¬ a ≤ t := fun t ht => by have := mem_range.mp ht;omega
    rw [if_neg h.not_ge,sum_eq_zero (fun t ht => by rw [if_neg (he t ht),zero_mul]),
      show a=n+1 by omega]
    ring

private theorem avg_layer (n : ℕ) (g : ℕ → ℕ) (hg : ∀ x, g x ≤ n) (f : ℕ → ℝ) :
    avg n (fun x => f (g x)) =
      f n + (∑ t ∈ range n, mass (2^n) (fun x => g x ≤ t) * (f t-f (t+1))) / (2:ℝ)^n := by
  simp_rw [fun x => layer f n (g x) (hg x)]
  rw [avg_plus,avg_const,avg,sum_comm]
  congr 2
  refine sum_congr rfl fun t _ => ?_
  rw [mass_eq,sum_mul]
  exact sum_congr rfl fun i _ => by by_cases h : g i ≤ t <;> simp [h]


theorem fee_avg (E i n d : ℕ) : avg n (fee E i n d) ≤ price E * loss n := by
  let g (x : ℕ) := if Gate n (BasinMean.count i n d x) (atX i d x) E then
    BasinMean.count i n d x else n
  have hg : ∀ x, g x ≤ n := by intro x; unfold g; split; exact count_bound ..; exact le_rfl
  have hprice := price_ge E
  have hu (t : ℕ) : mass (2^n) (fun x => g x ≤ t) ≤ price E * low n t := by
    by_cases ht : n ≤ t
    · apply le_trans _ (le_mul_of_one_le_left (mass_nonneg ..) hprice)
      exact mass_mono le_rfl (fun x _ _ => (best_bound _ _).trans ht)
    apply le_trans (b:=mass (2^n) (fun x => Gate n t (atX i d x) E))
    · apply mass_mono le_rfl
      intro x _ hx
      unfold g at hx
      split at hx
      next he => exact he.mono hx le_rfl
      exact (ht hx).elim
    unfold price
    linarith only [measure i d n t E,show 0 ≤ low n t from mass_nonneg ..]
  let f := fun v : ℕ => max (gap n - ((v:ℝ)-μ*n)) 0
  have hf : Antitone f := by
    intro i j hij
    exact max_le_max (sub_le_sub_left (sub_le_sub_right (by exact_mod_cast hij) _) _) le_rfl
  apply le_trans (b:=avg n (fun x => f (g x)))
  · apply avg_mono
    intro x
    unfold fee g
    split
    · exact le_rfl
    exact le_max_right ..
  change _ ≤ price E * avg n (fun x => f (best n x))
  rw [avg_layer n _ hg,avg_layer n _ (best_bound n),mul_add,←mul_div_assoc]
  apply add_le_add (le_mul_of_one_le_left (le_max_right ..) hprice)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu t) (sub_nonneg.mpr (hf (Nat.le_succ _)))

end Bounds.Rejoin
