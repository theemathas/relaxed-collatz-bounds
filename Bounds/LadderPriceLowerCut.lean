import Bounds.LadderPriceLowerCore

/-!
# Prices across a first passage

Use slope crossings with prescribed displacement. A long crossing
costs enough in operations alone. A short crossing can fail its price
target only by witnessing a rare weighted prefix. The two uses of the
time coefficient are kept distinct to preserve a strictly positive
margin after truncating the final segment.
-/

noncomputable section
namespace Bounds.Price
open Density Real

variable {r t p L C : ℝ} {x a b y e h T : ℕ}

theorem crossing_price (hr : 0 ≤ r) (ht : 0 ≤ t) (hc : 0 ≤ C)
    (hrel : (1+L*log 3)*t = r) (hl : L ≤ C)
    (hp : C*log 2 ≤ 1+p*(1+L*log 3)) (hL : 0 < L)
    (hd : 0 < drift p) (hh : C*log 2 ≤ (1+p-C*drift p)*h)
    (hg : drift p*h ≤ -log (slope a b)) (hg' : -log (slope a b) ≤ drift p*h+log 2)
    (q : Trace x a b y e) (good : ¬ Cut t p h x) :
    C*(-log (slope a b)) ≤ (a:ℝ)+b+r*e ∧ 0 < b := by
  have h₃ := log_pos (by norm_num : (1:ℝ)<3)
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have hmin : drift p*h ≤ b*log 2 := by
    rw [slope_log] at hg
    linarith only [hg,mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) h₃.le]
  by_cases hb : h < b
  · exact ⟨(long_crossing hc hh hg' hb).trans (le_add_of_nonneg_right (by positivity)),
      (Nat.zero_le h).trans_lt hb⟩
  have hc' : p*b < (a:ℝ)+t*e :=
    (lt_of_not_ge fun ha => good ⟨b,le_of_not_gt hb,hmin,ha⟩).trans_le (A_le t ht q)
  have hcoef : 0 ≤ 1+L*log 3 := by positivity
  have hcost := mul_le_mul_of_nonneg_left hc'.le hcoef
  rw [mul_add,← mul_assoc (1+L*log 3) t,hrel] at hcost
  constructor
  · rw [slope_log]
    linarith only [hcost,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg b),
      mul_le_mul_of_nonneg_right hl (mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) h₃.le)]
  by_contra! hz
  rw [show b = 0 by omega,Nat.cast_zero,zero_mul] at hmin
  have : 0 < C*log 2 := mul_pos (hL.trans_le hl) h₂
  have hh0 : h=0 := by
    have hu : (h:ℝ) ≤ 0 := nonpos_of_mul_nonpos_right hmin hd
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast hu)
  rw [hh0,Nat.cast_zero,mul_zero] at hh
  exact this.not_ge hh

theorem lower_remaining {a b y e i j f : ℕ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hL : 0 < L) (hl : L ≤ C)
    (hrel : (1+L*log 3)*t = r)
    (hp : C*log 2 ≤ 1+p*(1+L*log 3))
    (hp₀ : 0 ≤ p) (hd : 0 < drift p)
    (hh : 0 < h) (htime : C*log 2 ≤ (1+p-C*drift p)*h)
    (hx : 0 < x) (good : ¬ Hit (Cut t p h) T (2^h) x)
    (m : Mark x a b y e) (q : Trace y i j 1 f) (hT : a+b+i+j ≤ T) :
    C*(log x + log (slope a b) - (h+1:ℝ)*log 2) ≤ (i:ℝ)+j+r*f := by
  have hc := hL.le.trans hl
  by_cases hy : 2*2^h ≤ y
  · have hu : exp (-(drift p*h)) < 1 := exp_lt_one_iff.mpr (by
      have h' := mul_pos hd (Nat.cast_pos (α:=ℝ) |>.mpr hh)
      linarith)
    obtain ⟨a',b',z,e',u,v,g,w,q',hi,hj,hf,hh',hr'⟩ :=
      q.first hu (slope_remaining hp₀ q hy)
    obtain ⟨hg,hg'⟩ := crossing_log hh' hr'
    have good' : ¬ Cut t p h y := fun bad => good ⟨a,b,y,e,m,by omega,hy,bad⟩
    obtain ⟨hv,hb⟩ := crossing_price hr ht hc hrel hl hp hL hd htime hg hg' w.path good'
    have rest := lower_remaining hr ht hL hl hrel hp hp₀ hd hh htime hx good
      (m.append w) q' (by omega)
    rw [slope_add,log_mul (slope_pos _ _).ne' (slope_pos _ _).ne'] at rest
    rw [hi,hj,hf]
    push_cast
    linarith only [rest,hv]
  have hy' : (y:ℝ) ≤ 2*2^h := by exact_mod_cast le_of_not_ge hy
  have hlow := log_le_log (mul_pos (slope_pos a b) (Nat.cast_pos.mpr hx))
    (m.path.lower.trans hy')
  rw [log_mul (slope_pos _ _).ne' (by positivity),log_mul (by norm_num) (by positivity),log_pow]
    at hlow
  exact (mul_nonpos_of_nonneg_of_nonpos hc (by linarith only [hlow])).trans (by positivity)
termination_by j
decreasing_by omega

end Bounds.Price
