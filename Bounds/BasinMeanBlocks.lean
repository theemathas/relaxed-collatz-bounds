import Bounds.BasinMeanMoments

/-!
# One-sided second moments for arbitrary block lengths

For a process with a nonpositive conditional drift the square of
its positive part increases by at most the next conditional second
moment. The argument uses only finite dyadic averages.
-/
noncomputable section
namespace Bounds.BasinMean
open Real Finset Density
open scoped Classical

variable {C M g h D : ℝ} {n : ℕ}

def top (n : ℕ) (t : ℝ) := avg n fun x => (max (score n x-t) 0)^2
def bottom (n : ℕ) (t : ℝ) := avg n fun x => (max (t-score n x) 0)^2

private theorem pos_square (a b : ℝ) :
    (max (a+b) 0)^2 ≤ (max a 0)^2 + 2*max a 0*b + b^2 := by
  rw [show (max a 0)^2 + 2*max a 0*b + b^2 = (max a 0+b)^2 by ring]
  rcases le_total (a+b) 0 with h|h
  · rw [max_eq_right h];simpa using sq_nonneg (max a 0+b)
  rw [max_eq_left h]
  exact pow_le_pow_left₀ h (by gcongr;exact le_max_left ..) _

private theorem drift_sq {f : ℕ → ℝ} (u : ℝ)
    (hf : avg n f ≤ 0) (hs : avg n (fun x => (f x)^2) ≤ M) :
    avg n (fun x => (max (u+f x) 0)^2) ≤ (max u 0)^2 + M := by
  apply le_trans (avg_mono n fun x => pos_square u (f x))
  rw [avg_plus,avg_plus,avg_const,avg_mul]
  linarith only [hs,mul_nonpos_of_nonneg_of_nonpos (le_max_right u 0) hf]

private theorem diff_sq (n : ℕ) (f : ℕ → ℝ) (a : ℝ)
    (h : avg n (fun x => (f x)^2) ≤ M) :
    avg n (fun x => (f x-a)^2) ≤ 2*M+2*a^2 := by
  have hh (x) : (f x-a)^2 ≤ 2*(f x)^2 + 2*a^2 := by
    linarith only [sq_nonneg (f x+a)]
  apply le_trans (avg_mono n hh)
  rw [avg_plus,avg_mul,avg_const]
  linarith only [h]

theorem top_bound (hc : 1 ≤ C) (hd : Domination C)
    (hg : gap n ≤ g) (hs : 2*(C+1)*spread n + 2*g^2 ≤ M) (L : ℕ) :
    top (L*n) (L*g) ≤ L*M := by
  induction L with
  | zero => simp [top,score,avg_const]
  | succ L ih =>
    rw [Nat.succ_mul,top,avg_split]
    push_cast
    have hstep (d : ℕ) (h : d < 2^(L*n)) :
        avg n (fun x => (max (score (L*n+n) (d+2^(L*n)*x)-((L:ℝ)+1)*g) 0)^2) ≤
        (max (score (L*n) d-L*g) 0)^2 + M := by
      have h₁ : avg n (fun x => inc (L*n) n d x-g) ≤ 0 := by
        rw [avg_sub,avg_const]
        exact sub_nonpos.mpr ((upper ..).trans hg)
      have h₂ := diff_sq n _ g (second hc hd h n)
      have h₃ := drift_sq (score (L*n) d-L*g) h₁
        (h₂.trans (by linarith only [hs] : _ ≤ M))
      simpa only [score_add,show ∀ a b c e : ℝ, a+b-(c+1)*e=a-c*e+(b-e) from
        fun _ _ _ _ => by ring] using h₃
    apply (avg_local (L*n) hstep).trans
    rw [avg_plus,avg_const]
    unfold top at ih
    linarith only [ih]

theorem bottom_bound (hc : 1 ≤ C) (hd : Domination C)
    (hh : h ≤ gap n-C*loss n) (hs : 2*(C+1)*spread n + 2*h^2 ≤ M) (L : ℕ) :
    bottom (L*n) (L*h) ≤ L*M := by
  induction L with
  | zero => simp [bottom,score,avg_const]
  | succ L ih =>
    rw [Nat.succ_mul,bottom,avg_split]
    push_cast
    have hstep (d : ℕ) (h' : d < 2^(L*n)) :
        avg n (fun x => (max (((L:ℝ)+1)*h-score (L*n+n) (d+2^(L*n)*x)) 0)^2) ≤
        (max (L*h-score (L*n) d) 0)^2 + M := by
      have h₁ : avg n (fun x => h-inc (L*n) n d x) ≤ 0 := by
        rw [avg_sub,avg_const]
        exact sub_nonpos.mpr (hh.trans (lower hc hd h' n))
      have h₂ : avg n (fun x => (h-inc (L*n) n d x)^2) ≤ M := by
        simp_rw [show ∀ z : ℝ, (h-z)^2=(z-h)^2 from fun _ => by ring]
        exact (diff_sq n _ h (second hc hd h' n)).trans (by linarith only [hs])
      have h₃ := drift_sq (L*h-score (L*n) d) h₁ h₂
      simpa only [score_add,show ∀ a b c e : ℝ, (c+1)*e-(a+b)=c*e-a+(e-b) from
        fun _ _ _ _ => by ring] using h₃
    apply (avg_local (L*n) hstep).trans
    rw [avg_plus,avg_const]
    unfold bottom at ih
    linarith only [ih]

private theorem first_moment {f : ℕ → ℝ} (hd : 0 < D)
    (hu : avg n (fun x => (f x)^2) ≤ D^2) : avg n f ≤ D := by
  have h := avg_mono n (f:=fun x => 2*D*f x) (g:=fun x => (f x)^2+D^2)
    (fun x => by linarith only [sq_nonneg (f x-D)])
  rw [avg_mul,avg_plus,avg_const] at h
  apply le_of_mul_le_mul_left _ hd
  linarith only [hu,h]

theorem upper_loss (hD : 0 < D) (hg : gap n ≤ g) (ht : top n g ≤ D^2) :
    loss n ≤ g-gap n+D := by
  rw [loss_eq]
  have hh (x) : max (score n x-gap n) 0 ≤ (g-gap n) + max (score n x-g) 0 := by
    refine max_le ?_ (add_nonneg (sub_nonneg.mpr hg) (le_max_right ..))
    linarith only [le_max_left (score n x-g) 0]
  apply le_trans (avg_mono n hh)
  rw [avg_plus,avg_const]
  exact add_le_add_right (first_moment hD ht) _

private theorem sq_sides (x g h : ℝ) :
    x^2 ≤ 2*(max (x-g) 0)^2 + 2*(max (h-x) 0)^2 + (2*g^2+2*h^2) := by
  rcases le_total x 0 with hx|hx
  · have he : -x ≤ max (h-x) 0 + -h := by linarith only [le_max_left (h-x) 0]
    have h₁ := pow_le_pow_left₀ (neg_nonneg.mpr hx) he 2
    linarith only [h₁,sq_nonneg (max (h-x) 0+h),sq_nonneg (max (x-g) 0),sq_nonneg g]
  have he : x ≤ max (x-g) 0 + g := by linarith only [le_max_left (x-g) 0]
  have h₁ := pow_le_pow_left₀ hx he 2
  linarith only [h₁,sq_nonneg (max (x-g) 0-g),sq_nonneg (max (h-x) 0),sq_nonneg h]

theorem spread_bound (ht : top n g ≤ M) (hb : bottom n h ≤ M) :
    spread n ≤ 4*M+2*g^2+2*h^2 := by
  unfold spread
  apply le_trans (avg_mono n fun x => sq_sides (score n x) g h)
  rw [avg_plus,avg_plus,avg_mul,avg_mul,avg_const]
  unfold top at ht
  unfold bottom at hb
  linarith only [ht,hb]

end Bounds.BasinMean
