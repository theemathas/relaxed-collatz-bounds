import Bounds.RejoinSplit
import Bounds.RejoinSelect
import Bounds.RejoinSlow

/-! Average the savings over all cut positions. The exceptional
prefixes contribute at most one to the expectation. -/
noncomputable section
namespace Bounds.Rejoin
open Finset Density BasinMean Filter
open scoped Classical

variable {E i m d a x Q : ℕ}

def late (i m d a x : ℕ) :=
  5*a < 9*changeUp (d+2^i*x) i a ∨ 5*m < 9*changeUp (d+2^i*x) i m

def error (i m d a x : ℕ) : ℝ := if late i m d a x then m else 0

lemma error_bound (Q : ℕ) (hq : 1 ≤ Q) :
    ∀ᶠ m : ℕ in atTop, ∀ i d : ℕ, d < 2^i → avg m (error i m d (m/Q)) ≤ 1 := by
  filter_upwards [slow Q hq] with m hm
  intro i d hd
  have he : mass (2^m) (late i m d (m/Q)) * m ≤ (2:ℝ)^m := by
    unfold late changeUp
    simp only [best_shift]
    apply le_trans _ (hm i d hd)
    exact mul_le_mul_of_nonneg_right (mass_or ..) (by positivity)
  rw [avg,div_le_one (by positivity)]
  rw [mass_eq,sum_mul] at he
  simpa only [error,ite_mul,one_mul,zero_mul] using he

lemma basic (i m d x : ℕ) : gap m - inc i m d x ≤ m := by
  have h : mean m ≤ m := (avg_mono m (fun x => Nat.cast_le (α:=ℝ) |>.mpr
    (best_bound m x))).trans_eq (avg_const ..)
  unfold gap inc
  linarith only [h,Nat.cast_nonneg (α:=ℝ) (BasinMean.count i m d x)]

def Total (E i m d a x : ℕ) := ∑ s ∈ range (a+1), term E i m d s x

lemma regular (ha : a ≤ m) (S : Finset ℕ) (hs : S ⊆ range (a+1))
    (hc : a+1 ≤ 10000*S.card) (hg : ∀ s ∈ S, ready (d+2^i*x) i m s E) :
    ((a:ℝ)+1)*(gap m - inc i m d x) ≤ 10000*Total E i m d a x := by
  let D := max (gap m - inc i m d x) 0
  have h : (S.card:ℝ)*D ≤ Total E i m d a x := by
    rw [←nsmul_eq_mul,←sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (f:=fun s => term E i m d s x)
      (fun _ _ _ => term_nn ..))
    apply Finset.sum_le_sum
    intro s h
    have := mem_range.mp (hs h)
    exact max_le (deficiency (by omega) (hg _ h)) (term_nn ..)
  have h₁ : (a:ℝ)+1 ≤ 10000*S.card := by exact_mod_cast hc
  have h₂ : 0 ≤ D := le_max_right ..
  apply le_trans (mul_le_mul_of_nonneg_left (le_max_left (gap m-inc i m d x) 0)
    (show 0≤(a:ℝ)+1 by positivity))
  change ((a:ℝ)+1)*D ≤ _
  linarith only [h,mul_le_mul_of_nonneg_right h₁ h₂]

lemma estimate (h : Crossings) (Q : ℕ) (hq : 1 ≤ Q) :
    ∃ E : ℕ, ∀ᶠ m : ℕ in atTop, ∀ i d x : ℕ,
      ((↑(m/Q:ℕ):ℝ)+1)*(gap m-inc i m d x) ≤
      10000*Total E i m d (m/Q) x + ((↑(m/Q:ℕ):ℝ)+1)*error i m d (m/Q) x := by
  obtain ⟨E,hE⟩ := select h Q hq
  refine ⟨E,?_⟩
  filter_upwards [eventually_ge_atTop (200*Q)] with m hm
  intro i d x
  unfold error
  split
  next =>
    exact le_add_of_nonneg_of_le (mul_nonneg (by norm_num)
      (Finset.sum_nonneg (fun _ _ => term_nn ..)))
      (mul_le_mul_of_nonneg_left (basic ..) (by positivity))
  next hlate =>
    unfold late at hlate
    push Not at hlate
    obtain ⟨S,hs,hc,hg⟩ := hE m hm i (d+2^i*x) hlate.1 hlate.2
    rw [mul_zero,add_zero]
    exact regular (Nat.div_le_self ..) S hs hc hg

end Bounds.Rejoin
