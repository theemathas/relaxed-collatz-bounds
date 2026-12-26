import Bounds.LadderClockPass
import Bounds.VariableFirst

/-! Uniform contraction of logarithmic scales under resampling. -/

noncomputable section
namespace Bounds.Clock
open Finset Real Resample Density Variable

variable {N M d s : ℕ} {ε : ℝ}

theorem log2_bounds : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  exact ⟨by linarith only [log_two_gt_d9],
    by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩

structure Size (N d : ℕ) : Prop where
  hn : 0 < N
  hd : 1 ≤ d
  bits : 2^(1000*d) ≤ N
  lo : 500*d ≤ log N
  hi : log N ≤ 2000*d

theorem sized (hn : 0 < N) (hd : 1 ≤ scale N) : Size N (scale N) := by
  refine ⟨hn,hd,high_size N hn,?_,?_⟩
  · have h := log_le_log (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr (high_size N hn))
    push_cast at h
    rw [log_pow] at h
    push_cast at h
    linarith only [h,mul_le_mul_of_nonneg_left log2_bounds.1 (Nat.cast_nonneg (scale N))]
  have ht : N ≤ 2^(2000*scale N) := by
    apply (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le.trans
    exact Nat.pow_le_pow_right (by decide) (by unfold Resample.scale at *;omega)
  have h := log_le_log (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr ht)
  push_cast at h
  rw [log_pow] at h
  push_cast at h
  linarith only [h,mul_le_mul_of_nonneg_left log2_bounds.2 (Nat.cast_nonneg (scale N))]

theorem logs (h : Size N d) (hs : s ∈ good d ε) (hm : M = nextN N d s) :
    0 < M ∧ log M ≤ log N + (d:ℝ)*log 3 - s*log 2 ∧
    log N ≤ log M + (s:ℝ)+1 := by
  subst M
  have hs' : s < 3*d := mem_range.mp (mem_filter.mp hs).1
  have hp : 2^s ≤ N := (Nat.pow_le_pow_right (by decide) (by omega : s ≤ 1000*d)).trans h.bits
  have hx : N ≤ 3^d * N := Nat.le_mul_of_pos_left _ (by positivity)
  have he : 0 < nextN N d s := (Nat.one_le_div_iff (by positivity)).mpr (hp.trans hx)
  have hn := h.hn
  refine ⟨he,?_,?_⟩
  · have hh : (2:ℝ)^s * nextN N d s ≤ 3^d*N := by
      unfold nextN
      exact_mod_cast Nat.mul_div_le (3^d*N) (2^s)
    have hl := log_le_log (by positivity) hh
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow] at hl
    linarith only [hl]
  have hh : N ≤ 2^(s+1)*nextN N d s := by
    refine hx.trans ((Nat.lt_mul_div_succ (3^d*N) (by positivity : 0 < 2^s)).le.trans ?_)
    rw [pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ (show nextN N d s+1 ≤ 2*nextN N d s by omega)
  have hl := log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le (α:=ℝ) |>.mpr hh)
  push_cast at hl
  rw [log_mul (by positivity) (by positivity),log_pow] at hl
  push_cast at hl
  linarith only [hl,log2_bounds.2,mul_le_mul_of_nonneg_left log2_bounds.2 (Nat.cast_nonneg s)]

structure Step (N M d s : ℕ) (ε : ℝ) : Prop extends Size N d where
  hm : 0 < M
  lt : M < N
  pos : 0 < log M
  low : log N ≤ 2*log M
  high : log M ≤ (1-1/100000)*log N
  left : log N/10 ≤ (d:ℝ)+s+log M/10
  right : (d:ℝ)+s+rate*log M ≤ rate*log N+31*ε*d

theorem step (h : Size N d) (hε : ε ≤ 1/1000) (hs : s ∈ good d ε)
    (hm : M = nextN N d s) : Step N M d s ε := by
  obtain ⟨hm',h₁,h₂⟩ := logs h hs hm
  obtain ⟨h₃,h₄⟩ := abs_le.mp (mem_filter.mp hs).2
  have hd : (1:ℝ) ≤ d := by exact_mod_cast h.hd
  have hs' : (s:ℝ) < 3*d := by exact_mod_cast mem_range.mp (mem_filter.mp hs).1
  have h₅ := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg (α:=ℝ) d)
  have h₆ : log M ≤ (1-1/100000)*log N := by
    have hb : 1/20 ≤ log 2-log 3/2 := beta_lower
    have ht : (2*d:ℝ)-d/1000 ≤ s := by linarith only [h₃,h₅]
    linarith only [h.hi,hd,h₁,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg d),
      mul_le_mul_of_nonneg_left ht (log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
      mul_le_mul_of_nonneg_left log2_bounds.2 (Nat.cast_nonneg d)]
  have h₇ : log M < log N := by linarith only [h.lo,hd,h₆]
  have ht := rate_pos
  refine ⟨h,hm',Nat.cast_lt (α:=ℝ) |>.mp
    ((log_lt_log_iff (Nat.cast_pos.mpr hm') (Nat.cast_pos.mpr h.hn)).mp h₇),
    by linarith only [h.lo,h₂,hd,hs'],by linarith only [h.lo,h₂,hd,hs'],h₆,
    by linarith only [h₂,hd,Nat.cast_nonneg (α:=ℝ) s],?_⟩
  have hcost := rate_eq
  unfold β at hcost
  have hx : 0 ≤ rate*log 2 := mul_nonneg ht.le (by linarith only [log2_bounds.1])
  have hx' : rate*log 2 ≤ 30 := (mul_le_of_le_one_right ht.le log2_bounds.2).trans rate_le
  linarith only [mul_le_mul_of_nonneg_left h₁ ht.le,congrArg (·*(d:ℝ)) hcost,h₄,
    mul_le_mul_of_nonneg_left h₃ hx,mul_le_mul_of_nonneg_right hx'
      (show 0 ≤ ε*d by linarith only [h₃,h₄])]

end Bounds.Clock


/-!
# The square-root correction contracts

Let L=log N and u be the deviation parameter. Under the change to L'
we preserve u²L. The parameter grows and the slack decreases.
-/

namespace Bounds.Clock
open Real Finset Resample Variable

variable {L l u v : ℝ} {N M d s : ℕ}

def price (N : ℕ) (u : ℝ) := rate+10^12*√(u*log N)/log N

theorem paid (hn : 0 < log N) (u : ℝ) :
    price N u*log N=rate*log N+10^12*√(u*log N) := by
  rw [price,add_mul,div_mul_cancel₀ _ hn.ne']

theorem target (d : ℕ) (hd : (1:ℝ) ≤ d) (hu : 1 ≤ u) :
    1 ≤ √(u/d)*d ∧ √(u/d)*d = √(u*d) := by
  have hp := zero_lt_one.trans_le hd
  have hr := zero_le_one.trans hu
  have he : √(u/d)*d = √(u*d) := by
    calc
      _ = √(u/d)*√((d:ℝ)^2) := by rw [sqrt_sq hp.le]
      _ = _ := by rw [←sqrt_mul (by positivity)]; congr 1; field_simp
  exact ⟨by rw [he];exact one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hu hd),he⟩

theorem tolerance (h : Size N d) (hu : 10^12*u ≤ log N) :
    6*√(u/d) ≤ 1/1000 := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast h.hd
  have h₁ : √(u/d) ≤ 1/6000 := by
    rw [sqrt_le_iff]
    exact ⟨by norm_num,(div_le_iff₀ hd).mpr (by linarith only [hu,h.hi,hd])⟩
  linarith only [h₁]

theorem propagate (hl : 0 < l) (h₁ : L ≤ 2*l) (h₂ : l ≤ (1-1/100000)*L)
    (hu : 10^7 ≤ u) :
    ∃ v : ℝ, u+2 ≤ v ∧ v ≤ 2*u ∧ v^2*l=u^2*L ∧
      √(v*l) ≤ (1-1/1000000)*√(u*L) := by
  have hL : 0 < L := by linarith only [hl,h₂]
  have hv : 0 < u := by linarith only [hu]
  let v := √(u^2*L/l)
  have he : v^2*l=u^2*L := by
    rw [show v=√(u^2*L/l) by rfl,sq_sqrt (by positivity),div_mul_cancel₀ _ hl.ne']
  refine ⟨v,?_,?_,he,?_⟩
  · apply le_sqrt_of_sq_le
    rw [le_div_iff₀ hl]
    have hh : (u+2)^2*(1-1/100000) ≤ u^2 := by
      linarith only [hu,mul_le_mul_of_nonneg_right hu hv.le]
    exact le_trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))
      (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hh hL.le)
  · rw [show v=√(u^2*L/l) by rfl,sqrt_le_iff]
    exact ⟨by positivity,(div_le_iff₀ hl).mpr (by
      linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg u),
        mul_nonneg (sq_nonneg u) hl.le])⟩
  have hh : (0:ℝ) ≤ 1-1/1000000 := by norm_num
  rw [sqrt_le_iff]
  refine ⟨mul_nonneg hh (sqrt_nonneg _),?_⟩
  rw [mul_pow,sq_sqrt (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow]
  linarith only [congrArg (·*l) he,mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (sq_nonneg u) hL.le),mul_nonneg (sq_nonneg u) (sq_nonneg L)]

theorem step_shift (h : Step N M d s (6*√(u/d))) (hm : M=nextN N d s)
    (hu : 10^7 ≤ u) (hv : √(v*log M) ≤ (1-1/1000000)*√(u*log N)) :
    Shift (price N u) (price M v) N d s := by
  have hn := h.pos.trans (log_lt_log (Nat.cast_pos.mpr h.hm) (Nat.cast_lt.mpr h.lt))
  have hd : (1:ℝ) ≤ d := by exact_mod_cast h.hd
  have h₁ := (target d hd (show 1 ≤ u by linarith only [hu])).2
  have h₂ := sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (show (d:ℝ) ≤ log N by linarith only [hd,h.lo]) (show 0 ≤ u by linarith only [hu]))
  intro t ht ht'
  rw [←hm] at ht ht'
  rw [paid h.pos] at ht'
  rw [paid hn]
  constructor
  · linarith only [ht,h.left]
  linarith only [h.right,ht',hv,h₁,h₂,sqrt_nonneg (u*log N)]

end Bounds.Clock


/-! Reciprocal-cube and exponential costs along the chosen scales. -/

namespace Bounds.Clock
open Real Density Resample

variable {L l u v B : ℝ} {d : ℕ}

theorem reserve (hl : 0 < l) (hL : 0 < L) (h₁ : l ≤ (1-1/100000)*L)
    (h₂ : L ≤ 2000*d) (hb : 0 ≤ B) :
    B/(d:ℝ)^3 + 10^16*B/L^3 ≤ 10^16*B/l^3 := by
  have hd : 0 < (d:ℝ) := by linarith only [h₂,hL]
  have h₃ : B/(d:ℝ)^3 ≤ 2000^3*B/L^3 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le h₂ 3) hb]
  apply (add_le_add_left h₃ _).trans
  rw [←add_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le h₁ 3) hb,
    mul_nonneg hb (pow_nonneg hL.le 3)]

theorem spend (hv : u+2 ≤ v) : 2*exp (-u)+4*exp (-v) ≤ 4*exp (-u) := by
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp 2) (exp_pos (-v)).le
  rw [←exp_add] at hh
  have ht := exp_le_exp.mpr (show 2+ -v ≤ -u by linarith only [hv])
  linarith only [hh,ht,exp_pos (-v)]

theorem refund (hu : 0 < u) (h : u ≤ L) (hb : 0 ≤ B) :
    10^16*B/L^3 ≤ 10^16*B/(u^2*L) := by
  have hp := hu.trans_le h
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [pow_succ L 2]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le h _) hp.le

theorem terminal {N : ℕ} (hn : 0 < log N) (hu : log N ≤ 10^12*u) (z : ℕ) :
    fail (price N u) z N ≤ fail (benchmark+1) z N := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mass_mono le_rfl
  intro x _ h hx
  apply h
  obtain ⟨t,h₁,h₂,h₃⟩ := hx
  refine ⟨t,h₁,?_,h₃⟩
  rw [paid hn]
  have he : log N ≤ 10^12*√(u*log N) := by
    have hp : 0 < u := by linarith only [hn,hu]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu hn.le,mul_nonneg hp.le hn.le]
  change (t:ℝ) ≤ (Variable.rate+1)*log N at h₂
  linarith only [h₂,he]

end Bounds.Clock
