import Bounds.BasinAveragedBand

/-!
# Exponential moments at a controlled block scale

The estimate works with either sign. The first conditional moment
uses one of the two stochastic comparisons according to the sign.
-/
noncomputable section
namespace Bounds.BasinMean
open Real Density
open scoped Classical

variable {C u s : ℝ} {n m i d : ℕ}

private theorem mgf_step {f : ℕ → ℝ} (hf : ∀ x, |f x| ≤ u) (hu : u ≤ 1) :
    avg n (fun x => exp (f x)) ≤ exp (avg n f+u^2) := by
  have hh (x) : exp (f x) ≤ 1+f x+u^2 := by
    have h := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le ((hf x).trans hu))
    have hs := pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
    rw [sq_abs] at hs
    linarith only [hs,h]
  apply (avg_mono n hh).trans
  rw [avg_plus,avg_plus,avg_const,avg_const]
  linarith only [add_one_le_exp (avg n f+u^2)]

private theorem mean_inc (hc : 1 ≤ C) (hd : Domination C)
    (hd' : d < 2^i) (hu : 0 < u) (hs : Control C m (u*m)) :
    |avg m (inc i m d)| ≤ 10*C*(u*m) := by
  have h₁ := lower hc hd hd' m
  have h₂ := (upper i m d).trans hs.bias
  have h₃ := mul_le_mul_of_nonneg_left hs.first (zero_le_one.trans hc)
  have h₄ := mul_le_mul_of_nonneg_right hc (show (0:ℝ)≤u*m by positivity)
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,h₃,h₄,gap_nn m,show (0:ℝ)≤u*m by positivity]

private theorem inc_mgf (hu' : u ≤ 1)
    (hs : |avg m (inc i m d)| ≤ 10*C*(u*m))
    (ht : |s| *m=u) :
    avg m (fun x => exp (s*inc i m d x)) ≤ exp ((10*C+1)*|s| *u*m) := by
  have h₁ (x) : |s*inc i m d x| ≤ u := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (inc_abs ..) (abs_nonneg _)).trans_eq ht
  apply (mgf_step h₁ hu').trans
  rw [avg_mul,exp_le_exp]
  have h₂ := (le_abs_self (s*avg m (inc i m d)))
  rw [abs_mul] at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_left hs (abs_nonneg s),
    congrArg (·*u) ht]

theorem mgf_conditioned (hc : 1 ≤ C)
    (hm : 0 < m) (hu : 0<u) (hu' : u ≤ 1)
    (hs : ∀ i d : ℕ, d < 2^i → |avg m (inc i m d)| ≤ 10*C*(u*m))
    (ht : |s| *m=u) (n : ℕ) {a b : ℕ} (hb : b < 2^a) :
    avg n (fun x => exp (s*inc a n b x)) ≤ exp ((10*C+1)*|s| *u*n + u) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<m
    · apply le_trans _ (avg_const n _).le
      apply avg_mono
      intro x
      rw [exp_le_exp]
      have h := (le_abs_self (s*inc a n b x))
      rw [abs_mul] at h
      have h' := (inc_abs a n b x).trans (Nat.cast_le (α:=ℝ) |>.mpr hn.le)
      have hc' := zero_lt_one.trans_le hc
      linarith only [h,mul_le_mul_of_nonneg_left h' (abs_nonneg s),ht,
        show (0:ℝ) ≤ (10*C+1)*|s| *u*n by positivity]
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
    rw [add_comm] at hi
    have hs' := ih i (by omega)
    rw [hi,avg_split]
    simp only [inc_add,mul_add s,exp_add,avg_mul]
    apply le_trans (b:=avg i (fun d => exp (s*inc a i b d)*exp ((10*C+1)*|s| *u*m)))
    · exact avg_local i (fun d hd' => mul_le_mul_of_nonneg_left
        (inc_mgf hu' (hs (a+i) (b+2^a*d) (digits_lt hb hd')) ht) (exp_pos _).le)
    rw [avg_mul']
    apply le_trans (mul_le_mul_of_nonneg_right hs' (exp_pos _).le)
    rw [←exp_add,←exp_add]
    push_cast
    exact le_of_eq (by congr 1;ring)

theorem mgf_of_mean (hc : 1 ≤ C)
    (hm : 0 < m) (hu : 0<u) (hu' : u ≤ 1)
    (hs : ∀ i d : ℕ, d < 2^i → |avg m (inc i m d)| ≤ 10*C*(u*m))
    (ht : |s| *m=u) (n : ℕ) :
    avg n (fun x => exp (s*score n x)) ≤ exp ((10*C+1)*|s| *u*n + u) := by
  simpa only [inc_zero] using mgf_conditioned hc hm hu hu' hs ht n (a:=0) (b:=0) (by simp)

theorem mgf (hc : 1 ≤ C) (hd : Domination C)
    (hm : 0 < m) (hu : 0<u) (hu' : u ≤ 1) (hs : Control C m (u*m))
    (ht : |s| *m=u) (n : ℕ) :
    avg n (fun x => exp (s*score n x)) ≤ exp ((10*C+1)*|s| *u*n + u) :=
  mgf_of_mean hc hm hu hu' (fun _ _ hp => mean_inc hc hd hp hu hs) ht n

end Bounds.BasinMean
