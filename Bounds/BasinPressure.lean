import Bounds.BasinMean

/-!
# Negative exponential moments of the dyadic optimum

A polynomial comparison factor at each cut suffices for a uniform
finite approximation of the entire pressure curve on nonnegative tilts.
-/
noncomputable section
namespace Bounds.BasinMean
open Real Density Finset Filter RelaxedCollatz
open scoped Classical Topology

def PolynomialDomination (K : ℝ) : Prop :=
  ∀ i n d t : ℕ, d < 2^i →
    mass (2^n) (fun x => best (i+n) (d+2^i*x) ≤ best i d+t) ≤
      K*(n+1:ℝ)^2 * mass (2^n) (fun x => best n x ≤ t)

def logMoment (θ : ℝ) (n : ℕ) := log (moment n (-θ))

def pressure (θ : ℝ) := ⨆ n : ℕ, logMoment θ (n+1)/(n+1:ℝ)

variable {K θ : ℝ}

theorem positive (ht : 0 ≤ θ) (n : ℕ) : 0 < moment n (-θ) := by
  apply lt_of_lt_of_le (exp_pos (-θ*n))
  rw [←avg_const n (exp (-θ*n))]
  exact avg_mono n fun x => exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (by exact_mod_cast best_bound n x) (by linarith))

theorem nonpositive (ht : 0 ≤ θ) (n : ℕ) : logMoment θ n ≤ 0 := by
  apply log_nonpos (positive ht n).le
  apply le_trans _ (avg_const n 1).le
  exact avg_mono n fun x => exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

private theorem split (i n : ℕ) :
    moment (i+n) (-θ) =
      avg i (fun d => exp (-θ*best i d) * avg n (fun x => exp (-θ*count i n d x))) := by
  unfold moment
  rw [avg_split]
  simp_rw [←count_add,Nat.cast_add,mul_add,exp_add,avg_mul]

theorem log_super (ht : 0 ≤ θ) (i n : ℕ) :
    logMoment θ i + logMoment θ n ≤ logMoment θ (i+n) := by
  unfold logMoment
  rw [←log_mul (positive ht _).ne' (positive ht _).ne']
  apply log_le_log (mul_pos (positive ht _) (positive ht _))
  rw [split,moment,←avg_mul']
  apply avg_mono
  intro d
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  obtain ⟨y,hy⟩ := inherited i n d
  have ho : 3^(best i d)%2 ≠ 0 := by rw [three_pow_odd]; decide
  rw [moment,←avg_odd (fun x => exp (-θ*best n x)) (fun x => by simp only [best_mod]) y _ ho]
  exact avg_mono n fun x => exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (by exact_mod_cast hy x) (by linarith))

theorem log_sub (hk : 1 ≤ K) (hd : PolynomialDomination K) (ht : 0 ≤ θ) (i n : ℕ) :
    logMoment θ (i+n) ≤ logMoment θ i + (logMoment θ n + (log K+2*log (n+1:ℝ))) := by
  have hK := zero_lt_one.trans_le hk
  let C := K*(n+1:ℝ)^2
  have hc : 1 ≤ C := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ (by simp))
  have hh : log K+2*log (n+1:ℝ) = log C := by
    unfold C
    rw [log_mul hK.ne' (by positivity),log_pow]
    norm_num
  unfold logMoment
  rw [hh,add_comm (log _ : ℝ) (log C),←log_mul (by linarith : C ≠ 0) (positive ht n).ne',
    ←log_mul (positive ht i).ne' (mul_ne_zero (by linarith) (positive ht n).ne')]
  apply log_le_log (positive ht _)
  rw [split,moment,←avg_mul']
  apply avg_local
  intro d h
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply decreasing_at hc i n d (fun t => hd i n d t h)
    (f:=fun z => exp (-θ*(z:ℝ))) _ (exp_pos _).le
  exact fun _ _ h' => exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (by exact_mod_cast h') (by linarith))

theorem repeat_bounds (hk : 1 ≤ K) (hd : PolynomialDomination K) (ht : 0 ≤ θ) (m n : ℕ) :
    m*logMoment θ n ≤ logMoment θ (m*n) ∧
      logMoment θ (m*n) ≤ m*(logMoment θ n + (log K+2*log (n+1:ℝ))) := by
  induction m with
  | zero => simp [logMoment,moment,avg]
  | succ m ih =>
    rw [Nat.succ_mul]
    push_cast
    exact ⟨by linarith only [ih.1,log_super ht (m*n) n],
      by linarith only [ih.2,log_sub hk hd ht (m*n) n]⟩

theorem logMoment_le (ht : 0 ≤ θ) {n : ℕ} (hn : 0 < n) :
    logMoment θ n/n ≤ pressure θ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.cast_succ]
  apply le_ciSup (f:=fun i : ℕ => logMoment θ (i+1)/(i+1:ℝ)) _ m
  refine ⟨0,?_⟩
  rintro _ ⟨i,rfl⟩
  exact div_nonpos_of_nonpos_of_nonneg (nonpositive ht _) (by positivity)

theorem pressure_bound (hk : 1 ≤ K) (hd : PolynomialDomination K) (ht : 0 ≤ θ)
    {n : ℕ} (hn : 0 < n) :
    logMoment θ n/n ≤ pressure θ ∧
      pressure θ ≤ logMoment θ n/n + (log K+2*log (n+1:ℝ))/n := by
  refine ⟨logMoment_le ht hn,?_⟩
  rw [←add_div]
  apply ciSup_le
  intro m
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := (repeat_bounds hk hd ht n (m+1)).1
  rw [mul_comm n] at h
  have h' := h.trans (repeat_bounds hk hd ht (m+1) n).2
  push_cast at h'
  linarith only [h']

theorem log_error_limit (K c : ℝ) :
    Tendsto (fun n : ℕ => (log K+c*log (n+1:ℝ))/n) atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have h := (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hr
  have h₀ := (tendsto_const_nhds (x:=log K)).div_atTop tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def,pow_one,one_mul,add_assoc,add_neg_cancel,add_zero,
    ←mul_div_assoc,←add_div,mul_zero] using h₀.add (h.const_mul c)

theorem pressure_limit (hk : 1 ≤ K) (hd : PolynomialDomination K) (ht : 0 ≤ θ) :
    Tendsto (fun n : ℕ => logMoment θ n/n) atTop (𝓝 (pressure θ)) := by
  have h := (tendsto_const_nhds (x:=pressure θ)).sub (log_error_limit K 2)
  rw [sub_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact sub_le_iff_le_add.mpr (pressure_bound hk hd ht hn).2
  filter_upwards [eventually_gt_atTop 0] with n hn using logMoment_le ht hn

#print axioms pressure_limit
end Bounds.BasinMean
