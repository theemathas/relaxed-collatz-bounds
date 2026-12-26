import Bounds.BasinMean

/-!
# Bounds on conditional means and second moments

A lower bound for the conditional mean holds after every prefix.
Repeating the block shows that this lower bound cannot exceed the
limiting slope. Thus the gap to the limit is controlled by the
first centered absolute moment at the very same scale.
-/
noncomputable section
namespace Bounds.BasinMean
open Finset Real Density
open scoped Classical

variable {i n d : ℕ} {C : ℝ}

theorem upper (i n d : ℕ) : avg n (inc i n d) ≤ gap n := by
  rw [←avg_gap n]
  exact increasing i n d (f:=fun z => (z:ℝ)-μ*n)
    (fun _ _ h => sub_le_sub_right (Nat.cast_le.mpr h) _)

theorem lower (hc : 1 ≤ C) (hd : Domination C) (h : d < 2^i) (n : ℕ) :
    gap n - C*loss n ≤ avg n (inc i n d) := by
  let f := fun z : ℕ => max (gap n - ((z:ℝ)-μ*n)) 0
  have hf : Antitone f := by
    intro x y hxy
    exact max_le_max (sub_le_sub_left (sub_le_sub_right (Nat.cast_le.mpr hxy) _) _) le_rfl
  have hh : avg n (fun x => gap n-inc i n d x) ≤ C*loss n :=
    le_trans (avg_mono n (fun x => le_max_left (gap n-inc i n d x) 0))
      (decreasing hc hd h n hf (le_max_right ..))
  rw [avg_sub,avg_const] at hh
  linarith only [hh]

theorem second (hc : 1 ≤ C) (hd : Domination C) (h : d < 2^i) (n : ℕ) :
    avg n (fun x => (inc i n d x)^2) ≤ (C+1)*spread n := by
  let f := fun z : ℕ => max ((z:ℝ)-μ*n) 0 ^ 2
  let g := fun z : ℕ => max (μ*n-(z:ℝ)) 0 ^ 2
  have hf : Monotone f := by
    intro x y hxy
    exact pow_le_pow_left₀ (le_max_right ..)
      (max_le_max (sub_le_sub_right (Nat.cast_le.mpr hxy) _) le_rfl) _
  have hg : Antitone g := by
    intro x y hxy
    exact pow_le_pow_left₀ (le_max_right ..)
      (max_le_max (sub_le_sub_left (Nat.cast_le.mpr hxy) _) le_rfl) _
  have he (z : ℕ) : ((z:ℝ)-μ*n)^2 = f z + g z := by
    unfold f g
    rcases le_total (z:ℝ) (μ*n) with h'|h'
    · rw [max_eq_right (sub_nonpos.mpr h'),max_eq_left (sub_nonneg.mpr h')]
      ring
    rw [max_eq_left (sub_nonneg.mpr h'),max_eq_right (sub_nonpos.mpr h')]
    ring
  have h₁ : avg n (fun x => f (best n x)) + avg n (fun x => g (best n x)) = spread n := by
    rw [←avg_plus]
    simp only [←he,spread,score]
  have h₂ := increasing i n d hf
  have h₃ := decreasing hc hd h n hg (sq_nonneg _)
  simp only [inc,he,avg_plus]
  rw [←h₁]
  linarith only [h₂,h₃, avg_nn n (f:=fun x => g (best n x)) (fun _ => sq_nonneg _),
    mul_nonneg (zero_le_one.trans hc)
      (avg_nn n (f:=fun x => f (best n x)) (fun _ => sq_nonneg _))]

theorem gap_split (i n : ℕ) :
    gap (i+n) = gap i + avg i (fun d => avg n (inc i n d)) := by
  rw [←avg_gap,avg_split]
  simp only [score_add,avg_plus,avg_const,avg_gap]

theorem subadd (i n : ℕ) : gap (i+n) ≤ gap i + gap n := by
  rw [gap_split]
  exact add_le_add_right ((avg_mono i (fun d => upper i n d)).trans_eq (avg_const ..)) _

theorem multiple (m n : ℕ) : gap (m*n) ≤ m*gap n := by
  induction m with
  | zero => simp [gap,mean,avg_const]
  | succ m ih =>
    rw [Nat.succ_mul]
    push_cast
    linarith only [subadd (m*n) n,ih]

theorem repeat_lower (hc : 1 ≤ C) (hd : Domination C) (m n : ℕ) :
    m*(gap n-C*loss n) ≤ gap (m*n) := by
  induction m with
  | zero => simp [gap,mean,avg_const]
  | succ m ih =>
    rw [Nat.succ_mul,gap_split]
    have he : gap n-C*loss n ≤ avg (m*n) (fun d => avg n (inc (m*n) n d)) :=
      (avg_const (m*n) _).symm.le.trans (avg_local _ (fun _ h => lower hc hd h n))
    push_cast
    linarith only [ih,he]

theorem defect (hc : 1 ≤ C) (hd : Domination C) (n : ℕ) :
    gap n ≤ C*loss n := by
  cases n with
  | zero =>
    have := mul_nonneg (zero_le_one.trans hc) (loss_nn 0)
    simpa [gap,mean,avg_const] using this
  | succ n =>
    by_contra! h
    have hp : 0 < ((n+1:ℕ):ℝ) := by positivity
    obtain ⟨m,hm,h'⟩ := μ_test
      (lt_add_of_pos_right μ (div_pos (sub_pos.mpr h) hp))
    have hh := repeat_lower hc hd m (n+1)
    rw [mul_comm m (n+1)] at hh
    have h₁ := hh.trans (multiple (n+1) m)
    rw [add_mul,div_mul_eq_mul_div,←sub_lt_iff_lt_add',lt_div_iff₀ hp] at h'
    unfold gap at h₁
    unfold gap at h'
    linarith only [h',h₁]

end Bounds.BasinMean
