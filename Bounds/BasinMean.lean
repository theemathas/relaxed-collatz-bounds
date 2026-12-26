import Bounds.DensityExponential

/-!
# Conditional increments of the optimal up count

The only nontrivial probabilistic input is a lower-tail comparison
uniform in the already revealed low bits. The opposite stochastic
order follows by concatenating optimal words.
-/
noncomputable section
namespace Bounds.BasinMean
open Finset Real Density RelaxedCollatz
open scoped Classical

def Domination (C : ℝ) : Prop :=
  ∀ i n d t : ℕ, d < 2^i →
    mass (2^n) (fun x => best (i+n) (d+2^i*x) ≤ best i d+t) ≤
      C * mass (2^n) (fun x => best n x ≤ t)

def score (n x : ℕ) : ℝ := best n x - μ*n
def gap (n : ℕ) : ℝ := mean n - μ*n
def loss (n : ℕ) := avg n fun x => max (gap n - score n x) 0
def spread (n : ℕ) := avg n fun x => (score n x)^2
def count (i n d x : ℕ) := best (i+n) (d+2^i*x) - best i d
def inc (i n d x : ℕ) : ℝ := count i n d x - μ*n

variable {i n d : ℕ} {C : ℝ}

theorem avg_local {f g : ℕ → ℝ} (n : ℕ) (h : ∀ x < 2^n, f x ≤ g x) :
    avg n f ≤ avg n g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x hx => h x (mem_range.mp hx))) (by positivity)

theorem avg_nn {f : ℕ → ℝ} (n : ℕ) (h : ∀ x, 0 ≤ f x) : 0 ≤ avg n f :=
  (avg_const n 0).symm.le.trans (avg_mono n h)

theorem avg_plus (n : ℕ) (f g : ℕ → ℝ) :
    avg n (fun x => f x+g x) = avg n f+avg n g := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

theorem avg_sub (n : ℕ) (f g : ℕ → ℝ) :
    avg n (fun x => f x-g x) = avg n f-avg n g := by
  rw [avg,avg,avg,sum_sub_distrib,sub_div]

theorem avg_gap (n : ℕ) : avg n (score n) = gap n := by
  unfold score gap mean
  rw [avg_sub,avg_const]

theorem gap_nn (n : ℕ) : 0 ≤ gap n := sub_nonneg.mpr (μ_mean n)
theorem loss_nn (n : ℕ) : 0 ≤ loss n := avg_nn n (fun _ => le_max_right ..)
theorem spread_nn (n : ℕ) : 0 ≤ spread n := avg_nn n (fun _ => sq_nonneg _)

theorem loss_eq (n : ℕ) : loss n = avg n (fun x => max (score n x-gap n) 0) := by
  have he (x : ℕ) : max (gap n-score n x) 0 =
      max (score n x-gap n) 0+(gap n-score n x) := by
    simp only [max_def]
    split_ifs <;> linarith
  simp only [loss,he,avg_plus,avg_sub,avg_const,avg_gap,sub_self,add_zero]

theorem count_add (i n d x : ℕ) :
    best i d + count i n d x = best (i+n) (d+2^i*x) := by
  unfold count
  apply Nat.add_sub_of_le
  rw [← best_shift d i x]
  exact best_mono (by omega) _

theorem score_add (i n d x : ℕ) :
    score (i+n) (d+2^i*x) = score i d + inc i n d x := by
  rw [score,score,inc,←count_add]
  push_cast
  ring

theorem inherited (i n d : ℕ) :
    ∃ y : ℕ, ∀ x, count i n d x ≤ best n (y+3^(best i d)*x) := by
  obtain ⟨y,h⟩ := best_run i d
  refine ⟨y,?_⟩
  intro x
  obtain ⟨z,p⟩ := best_run n (y+3^(best i d)*x)
  have ht := best_le ((runs_plus h x).append p)
  rw [←count_add] at ht
  omega

theorem count_bound (i n d x : ℕ) : count i n d x ≤ n := by
  obtain ⟨_,h⟩ := inherited i n d
  exact (h x).trans (best_bound ..)

theorem increasing (i n d : ℕ) {f : ℕ → ℝ} (hf : Monotone f) :
    avg n (fun x => f (count i n d x)) ≤ avg n (fun x => f (best n x)) := by
  obtain ⟨y,hy⟩ := inherited i n d
  have ho : 3^(best i d)%2 ≠ 0 := by rw [three_pow_odd]; decide
  rw [←avg_odd (fun x => f (best n x)) (fun x => by simp only [best_mod]) y _ ho]
  exact avg_mono n (fun x => hf (hy x))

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

theorem decreasing_at (hc : 1 ≤ C) (i n d : ℕ)
    (hd : ∀ t : ℕ, mass (2^n) (fun x => best (i+n) (d+2^i*x) ≤ best i d+t) ≤
      C * mass (2^n) (fun x => best n x ≤ t))
    {f : ℕ → ℝ} (hf : Antitone f) (hn : 0 ≤ f n) :
    avg n (fun x => f (count i n d x)) ≤ C*avg n (fun x => f (best n x)) := by
  have hu (t : ℕ) : mass (2^n) (fun x => count i n d x ≤ t) ≤
      C * mass (2^n) (fun x => best n x ≤ t) := by
    apply le_trans _ (hd t)
    exact mass_mono le_rfl (fun x _ hx => (count_add i n d x).symm.le.trans
      (Nat.add_le_add_left hx _))
  rw [avg_layer n _ (count_bound i n d),avg_layer n _ (best_bound n),mul_add,←mul_div_assoc]
  apply add_le_add (le_mul_of_one_le_left hn hc)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu t) (sub_nonneg.mpr (hf (Nat.le_succ _)))

theorem decreasing (hc : 1 ≤ C) (hd : Domination C) (h : d < 2^i)
    (n : ℕ) {f : ℕ → ℝ} (hf : Antitone f) (hn : 0 ≤ f n) :
    avg n (fun x => f (count i n d x)) ≤ C*avg n (fun x => f (best n x)) :=
  decreasing_at hc i n d (fun t => hd i n d t h) hf hn

end Bounds.BasinMean
