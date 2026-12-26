import Bounds.LadderPolicyPath
import Bounds.Exponential

/-!
# Bounded cumulative additive error along a cost-minimizing prefix

At distance s from the stopping time the current input y must satisfy
s ≤ R (floor log₂ y)². Even the crude bound s² = O_R(y) is enough to
sum the logarithmic errors in replacing individual up factors by 3.
-/

noncomputable section
namespace Bounds.Tally
open Real Density Plan

variable {x y t R a b e : ℕ}

def K (R : ℕ) : ℝ := R^2 * 65536

theorem size (hx : 0<x) (ht : t ≤ score R x) : (t:ℝ)^2 ≤ K R * x := by
  have hh : (Nat.log 2 x)^4 ≤ 65536*x := by
    by_cases hl : 16 ≤ Nat.log 2 x
    · have h₁ := (log_four hl).trans (Nat.pow_log_le_self 2 hx.ne')
      omega
    have h₁ := Nat.pow_le_pow_left (show Nat.log 2 x ≤ 16 by omega) 4
    omega
  have h₂ := Nat.pow_le_pow_left (ht.trans (now R x)) 2
  rw [mul_pow,←pow_mul] at h₂
  unfold K
  rw [mul_assoc]
  exact_mod_cast h₂.trans (Nat.mul_le_mul_left _ hh)

def allowance (R t : ℕ) : ℝ := 2*K R - 2*K R/(t+1:ℝ)

theorem inc (hx : 0<x) (ht : t+1 ≤ score R x) :
    1/(x:ℝ) + allowance R t ≤ allowance R (t+1) := by
  have hh := size hx ht
  rw [allowance,allowance]
  push_cast at hh ⊢
  field_simp
  linarith only [hh,mul_le_mul_of_nonneg_left hh (show 0≤(t:ℝ)+1 by positivity),
    sq_nonneg (t:ℝ),Nat.cast_nonneg (α:=ℝ) t]

theorem upper (hx : 0<x) :
    log (3*x+1:ℕ) ≤ log x+log 3+1/(x:ℝ) := by
  have hp : 0<(x:ℝ) := by positivity
  have hh := log_le_sub_one_of_pos
    (show (0:ℝ)<(3*x+1)/(3*x) by positivity)
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) hp.ne'] at hh
  push_cast
  field_simp at hh ⊢
  linarith only [hh]

theorem defect (q : Trace x a b y e) (hx : 0<x) (he : e=0)
    (h : a+b+score R y ≤ score R x) :
    log y+b*log 2 ≤ log x+a*log 3+allowance R (a+b) := by
  induction q with
  | nil => simp [allowance]
  | @up x a b y e q ih =>
    have ho : x%2 ≠ 0 := by split at he <;> omega
    have hc := cost R x 1
    simp only [Function.iterate_one,Prefix.ordinary,if_neg ho] at hc
    have hi := ih (by omega) (by split at he <;> omega) (by omega)
    have hg := inc (t:=a+b) (R:=R) hx (by omega)
    rw [show a+1+b=a+b+1 by omega]
    push_cast
    linarith only [hi,hg,upper hx]
  | @down x a b y e q ih =>
    have hc := cost R (2*x) 1
    rw [show Prefix.ordinary^[1] (2*x)=x by simp [Prefix.ordinary]] at hc
    have hp : 0<x := by omega
    have hi := ih hp he (by omega)
    have hg := inc (t:=a+b) (R:=R) hx (by omega)
    rw [←Nat.add_assoc]
    push_cast at hg ⊢
    rw [log_mul (by norm_num) (by positivity)]
    linarith only [hi,hg,show 0 ≤ 1/(2*(x:ℝ)) by positivity]

theorem position (q : Trace x a b y 0) (hx : 0<x)
    (h : a+b+score R y ≤ score R x) :
    |a*log 6 - (a+b:ℕ)*log 2 + log x| ≤ 2*K R + log y := by
  have hy := q.pos hx
  have hc := defect q hx rfl h
  have hh := log_le_log (mul_pos (slope_pos a b) (Nat.cast_pos.mpr hx)) q.lower
  rw [log_mul (slope_pos ..).ne' (by positivity),slope_log] at hh
  have hp : 0 ≤ K R := by unfold K;positivity
  have hl : allowance R (a+b) ≤ 2*K R := sub_le_self _ (by positivity)
  rw [show (6:ℝ) = 2*3 by norm_num, log_mul (by norm_num) (by norm_num),Nat.cast_add]
  apply abs_le.mpr
  constructor <;> linarith only [hh,hc,hp,hl,log_nat_nonneg y]

#print axioms position
end Bounds.Tally
