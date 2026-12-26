import Bounds.LiftLaw

/-!
# A finite concentration estimate for the ordinary clock

The tolerance can vary with the number of ups. Estimate the cumulative
distribution at the two endpoints of a central interval to avoid any
factor for the number of possible times.
-/

noncomputable section
namespace Bounds.Clock
open Finset Real Resample Tao
open scoped Classical

variable {d s : ℕ} {t ε : ℝ}

def cdf (s d : ℕ) : ℝ := ∑ i ∈ range (s+1), prob d i

theorem cdf_step (s d : ℕ) :
    cdf (s+1) (d+1) = (cdf s (d+1)+cdf s d)/2 := by
  have hp (j : ℕ) : prob (d+1) (j+1) = (prob (d+1) j + prob d j)/2 := by
    unfold prob
    rw [words_succ,card_union_of_disjoint (disjoint_succ j d),
      card_image_of_injOn (inj_succ j d),Nat.cast_add,pow_succ]
    ring
  unfold cdf
  rw [sum_range_succ']
  simp_rw [hp,div_eq_mul_inv,←sum_mul,sum_add_distrib]
  simp [prob]

private theorem mgf (x t : ℝ) :
    (exp (x-t)+exp (x+t))/2 ≤ exp (x+t^2/2) := by
  rw [sub_eq_add_neg,exp_add,exp_add,exp_add]
  have h := mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq t) (exp_pos x).le
  rw [cosh_eq] at h
  linarith only [h]

private theorem shift (d s : ℕ) (t : ℝ) :
    (exp (t*(s-2*(d+1:ℝ))+t^2/2*s)+exp (t*(s-2*(d:ℝ))+t^2/2*s))/2 ≤
      exp (t*((s+1:ℝ)-2*(d+1:ℝ))+t^2/2*(s+1:ℝ)) := by
  convert mgf (t*((s+1:ℝ)-2*(d+1:ℝ))+t^2/2*s) t using 1 <;> ring_nf

theorem cdf_estimate (s d : ℕ) (ht : 0 < t) :
    cdf s d ≤ exp (t*(s-2*(d:ℝ))+t^2/2*s) ∧
    1-cdf s d ≤ exp (-t*(s-2*(d:ℝ))+t^2/2*s) := by
  have hz (s : ℕ) : cdf s 0 = 1 := by simp [cdf,prob,sum_range_succ']
  induction s generalizing d with
  | zero =>
    cases d with
    | zero => simp [hz]
    | succ d =>
      rw [show cdf 0 (d+1)=0 by simp [cdf,prob]]
      exact ⟨(exp_pos _).le,by
        rw [sub_zero,Nat.cast_zero,zero_sub,neg_mul_neg]
        exact one_le_exp (by positivity)⟩
  | succ s ih =>
    cases d with
    | zero =>
      rw [hz]
      exact ⟨one_le_exp (by simp only [Nat.cast_zero,mul_zero,sub_zero]; positivity),
        by rw [sub_self];exact (exp_pos _).le⟩
    | succ d =>
      rw [cdf_step]
      have h := ih (d+1)
      push_cast at h ⊢
      have h₁ := shift d s (-t)
      rw [neg_sq] at h₁
      exact ⟨le_trans (by linarith only [h.1,(ih d).1]) (shift d s t),
        le_trans (by linarith only [h.2,(ih d).2]) h₁⟩

theorem full (d : ℕ) (ht : 0 < t) (hu : 6*t ≤ 1) (hv : 1 ≤ t*d) :
    Full d (6*t) (2*exp (-(t^2)*d)) := by
  have hn : 0 ≤ (d:ℝ) := by positivity
  have hm := mul_le_mul_of_nonneg_right hu hn
  let a := ⌊2*d-4*t*d⌋₊
  let b := ⌊2*d+4*t*d⌋₊
  have ha : (a:ℝ) ≤ 2*d-4*t*d := Nat.floor_le (by linarith only [hn,hm])
  have ha' : 2*d-4*t*d < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have hb : (b:ℝ) ≤ 2*d+4*t*d := Nat.floor_le (by positivity)
  have hb' : 2*d+4*t*d < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have hl : (b:ℝ) < 3*d := by linarith only [hv,hm,hb]
  have left : cdf a d ≤ exp (-(t^2)*d) := by
    apply (cdf_estimate a d ht).1.trans
    rw [exp_le_exp]
    have h₀ : (a:ℝ) ≤ 3*d := by linarith only [ha,hv,hn]
    linarith only [mul_le_mul_of_nonneg_left ha ht.le,
      mul_le_mul_of_nonneg_left h₀ (sq_nonneg t),mul_nonneg (sq_nonneg t) hn]
  have right : 1-cdf b d ≤ exp (-(t^2)*d) := by
    apply (cdf_estimate b d ht).2.trans
    rw [exp_le_exp]
    have h₀ : 2*d+3*t*d ≤ (b:ℝ) := by linarith only [hv,hb']
    linarith only [mul_le_mul_of_nonneg_left h₀ ht.le,
      mul_le_mul_of_nonneg_left hl.le (sq_nonneg t),mul_nonneg (sq_nonneg t) hn]
  have sub : range (b+1) \ range (a+1) ⊆ good d (6*t) := by
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    have hi₁ : (a:ℝ) < i := Nat.cast_lt.mpr (by have := mt mem_range.mpr hi';omega)
    have hi₂ : (i:ℝ) ≤ b := Nat.cast_le.mpr (by have := mem_range.mp hi;omega)
    refine mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast hi₂.trans_lt hl),abs_le.mpr ?_⟩
    constructor <;> linarith only [ha',hi₁,hi₂,hb,hv]
  have hab : a ≤ b := Nat.cast_le (α:=ℝ) |>.mp (by linarith only [ha,hb',hv])
  have h := sum_le_sum_of_subset_of_nonneg (f:=prob d) sub (fun _ _ _ => prob_nn ..)
  have e := sum_sdiff (f:=prob d) (range_mono (Nat.succ_le_succ hab))
  unfold cdf at left right
  unfold Full
  linarith only [left,right,h,e]

end Bounds.Clock
