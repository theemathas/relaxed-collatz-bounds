import Bounds.LadderTrackClip
import Bounds.LadderTrackScale

/-!
# First passage CDF tests compared to the common score

Both the centering and the scale below use the logarithm of the
individual ratio x/y. Upward operations and halvings each have cost one.
-/

noncomputable section
namespace Bounds.Track
open Real Density Finset Variable Plan Filter Normal
open scoped Classical Topology

variable {x N u : ℕ} {y c r t : ℝ}

def By (x : ℕ) (y t : ℝ) : Prop :=
  ∃ j : ℕ, Cross y x j ∧ (j:ℝ) ≤ rate*log (x/y)+t*√(log (x/y))

def baseScore (N i : ℕ) := normalized (score 1) N (i+1)

theorem base_law : ArrayCLT baseScore :=
  (score_clt (R:=1) le_rfl).array.shift

theorem roots {L l : ℝ} (hr : 0<r) (h : l ≤ L) (h₁ : L-l ≤ r^2*L)
    (hl : 0<L) : |√L-√l| ≤ r*√L := by
  have hh := sqrt_le_sqrt h
  rw [abs_of_nonneg (sub_nonneg.mpr hh)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hl.le]
  linarith only [mul_nonneg (sqrt_nonneg l) (sub_nonneg.mpr hh),
    sq_sqrt hl.le,show l≤(√l)^2 by rw [sq_sqrt'];exact le_max_left ..,h₁]

theorem gap (hr : 0<r) (hx : 0<x) (hN : 0<N)
    (h : N*r ≤ x) : log N-log x ≤ 1/r := by
  have hh : (N:ℝ)/x ≤ 1/r := by
    rw [div_le_div_iff₀ (by positivity) hr,one_mul]
    exact h
  rw [←log_div (by positivity) (by positivity)]
  exact (log_le_sub_one_of_pos (by positivity)).trans
    ((sub_le_self _ zero_le_one).trans hh)

theorem compare (hN : 0<log N) (hr : 0<r)
    (hs : 1/r ≤ r*√(log N)) (hs' : 1/r ≤ r^2/2*log N)
    (hc : c≤r^2/2) (hf : Follows u c r N x)
    (hx : 0<x) (hx' : x≤N) (hh : N*r ≤ x)
    (hy : (2:ℝ)^u ≤ y) (hy' : log y ≤ c*log N) (t : ℝ) :
    Matches (By x y t) (normalized (score 1) N x) t ((31+|t|)*r) := by
  obtain ⟨j,hj,hg⟩ := hf y hy hy'
  have hp : 0<y := lt_of_lt_of_le (by positivity) hy
  have hl : 0≤log y := log_nonneg ((one_le_pow₀ (by norm_num)).trans hy)
  have hn : 0<N := hx.trans_le hx'
  have hm := log_le_log (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hx')
  have hd := gap hr hx hn hh
  have hd' : rate*(log N-log x) ≤ 30*(r*√(log N)) :=
    mul_le_mul rate_le (hd.trans hs) (sub_nonneg.mpr hm) (by norm_num)
  have hd₀ := mul_nonneg rate_pos.le (sub_nonneg.mpr hm)
  have hu : |√(log N)-√(log (x/y))| ≤ r*√(log N) := by
    rw [log_div (Nat.cast_pos.mpr hx).ne' hp.ne']
    apply roots hr (by linarith only [hm,hl]) _ hN
    linarith only [hd,hs',hy',mul_le_mul_of_nonneg_right hc hN.le]
  have ht : |t*(√(log N)-√(log (x/y)))| ≤ |t| * (r*√(log N)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg t)
  rw [log_div (Nat.cast_pos.mpr hx).ne' hp.ne'] at ht
  have hpos := Real.sqrt_pos.mpr hN
  constructor
  · intro h
    rw [normalized,div_le_iff₀ hpos] at h
    refine ⟨_,hj,?_⟩
    rw [log_div (Nat.cast_pos.mpr hx).ne' hp.ne']
    linarith only [h,hd',(abs_le.mp ht).2,(abs_le.mp hg).1]
  rintro ⟨j',hj',h⟩
  rw [←hj.unique hj',log_div (Nat.cast_pos.mpr hx).ne' hp.ne'] at h
  rw [normalized,div_le_iff₀ hpos]
  linarith only [h,hd₀,(abs_le.mp ht).1,(abs_le.mp hg).2,
    mul_nonneg hr.le hpos.le]

end Bounds.Track
