import Bounds.BasinPressureGate

/-!
# Exponential discount at the true crossing length

Skipping k fresh bits costs at least 5k/8−1 ups. Ordinary continuation
costs only k/2 ups on average. The resulting geometric gain pays for
the linearly many possible offsets at that crossing.
-/
noncomputable section
namespace Bounds.BasinMean
open Density RelaxedCollatz Real Finset
open scoped Classical

variable {k n K t : ℕ} {θ q : ℝ}

def cutTilt (θ : ℝ) := min θ 2
def ratioTilt (θ : ℝ) := exp (-(cutTilt θ)/8)
def factor (K : ℕ) (θ : ℝ) :=
  1 + exp 2*(K+3:ℝ)/(1-ratioTilt θ)^2

theorem ratioTilt_lt (ht : 0 < θ) : ratioTilt θ < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (lt_min ht (by norm_num)))
    (by norm_num))

theorem factor_ge (K : ℕ) (θ : ℝ) : 1 ≤ factor K θ := by
  unfold factor
  exact le_add_of_nonneg_right (by positivity)

theorem extra_high (k : ℕ) : 5*(k:ℝ) ≤ 8*((extra k:ℝ)+1) := by
  have h : 2^k ≤ 3^(extra k+1) := (Nat.lt_pow_succ_log_self (by decide : 1<3) (2^k)).le
  have hh := Nat.pow_le_pow_left h 5
  rw [←pow_mul,mul_comm k,←pow_mul,mul_comm _ 5,pow_mul 3] at hh
  have ht := hh.trans (Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) _)
  rw [←pow_mul] at ht
  exact_mod_cast (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ht

private theorem cost_one (ht : 0 < θ) : -(cutTilt θ)/2 ≤ logMoment θ 1 := by
  rcases le_total θ 2 with h|h
  · have h₀ : best 1 0 = 0 := Nat.eq_zero_of_le_zero (best_le (.down (.nil 0)))
    have h₁ := Nat.cast_le (α:=ℝ) |>.mpr (best_bound 1 1)
    have hm : mean 1 ≤ 1/2 := by
      norm_num [mean,avg,sum_range_succ,h₀]
      rw [Nat.cast_one] at h₁
      linarith
    rw [cutTilt,min_eq_left h]
    linarith only [mean_tilt ht.le 1,mul_le_mul_of_nonneg_left hm ht.le]
  rw [cutTilt,min_eq_right h]
  have hc := logCDF_tilt ht.le 1 0
  have h' := logCDF_lb 1 0
  norm_num at hc h'
  linarith only [h',hc,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem logMoment_cost (ht : 0 < θ) (k : ℕ) :
    -(cutTilt θ)/2*k ≤ logMoment θ k := by
  induction k with
  | zero => simp [logMoment,moment,avg]
  | succ k ih =>
    rw [Nat.cast_succ]
    linarith only [ih,cost_one ht,log_super ht.le k 1]

theorem no_cross (ht : 0 < θ) (hn : 2^n < 3^t) :
    exp (-θ*t) ≤ moment n (-θ) := by
  have h : n ≤ 2*t := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [pow_mul]
    exact hn.le.trans (Nat.pow_le_pow_left (by decide) t)
  have hs : (n:ℝ) ≤ 2*t := by exact_mod_cast h
  have hx : cutTilt θ ≤ θ := min_le_left ..
  rw [←log_le_log_iff (exp_pos _) (positive ht.le _),log_exp]
  change _ ≤ logMoment θ n
  linarith only [logMoment_cost ht n,mul_le_mul_of_nonneg_left hs ht.le,
    mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) n)]

theorem discounted (ht : 0 < θ) (hk : k ≤ n) :
    exp (-θ*extra k)*moment (n-k) (-θ) ≤ (exp 2*ratioTilt θ^k)*moment n (-θ) := by
  have h₁ : cutTilt θ ≤ θ := min_le_left ..
  have h₂ : cutTilt θ ≤ 2 := min_le_right ..
  have h₃ : 0 ≤ cutTilt θ := le_min ht.le (by norm_num)
  have ha := log_super ht.le k (n-k)
  rw [Nat.add_sub_of_le hk] at ha
  rw [ratioTilt,←log_le_log_iff (mul_pos (exp_pos _) (positive ht.le _))
    (mul_pos (mul_pos (exp_pos _) (pow_pos (exp_pos _) _)) (positive ht.le _)),
    log_mul (exp_pos _).ne' (positive ht.le _).ne',log_exp,
    log_mul (by positivity) (positive ht.le _).ne',log_mul (exp_pos _).ne'
      (by positivity),log_pow,log_exp,log_exp]
  unfold logMoment at ha
  have hh := logMoment_cost ht k
  unfold logMoment at hh
  linarith only [ha,hh,h₂,mul_le_mul_of_nonneg_left (extra_high k) h₃,
    mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) (extra k))]

theorem geometric_linear (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    ∑ k ∈ range n, ((k:ℝ)+1)*q^k ≤ 1/(1-q)^2 := by
  have ha (m : ℕ) :
      (∑ k ∈ range m, ((k:ℝ)+1)*q^k)*(1-q)^2 + q^m*(1+m*(1-q)) = 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,pow_succ q m,Nat.cast_succ]
      linarith only [ih]
  rw [le_div_iff₀ (pow_pos (sub_pos.mpr hq') _)]
  have := sub_pos.mpr hq'
  linarith only [ha n,show 0 ≤ q^n*(1+n*(1-q)) by positivity]

end Bounds.BasinMean
