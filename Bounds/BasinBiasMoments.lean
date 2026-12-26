import Bounds.BasinBiasExp

/-! All fixed moments about the common center and a bound on the
actual mean optimal time. -/
noncomputable section
namespace Bounds.BasinMean
open Real Density Filter Finset
open scoped Classical

variable {k N x : ℕ}

private theorem by_exp {t : ℝ} (ht : 0 ≤ t) (p : ℕ) :
    t^p ≤ exp t * p.factorial :=
  (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp t ht p)

/-- Simultaneous factorial bounds for all powers of the normalized
deviation. The threshold on the sample size is independent of p. -/
theorem ratio_moments :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,
      (∑ x ∈ range N, (deviationRatio k (x+1))^p) ≤
        (N*C)*((↑((k+1)*p).factorial:ℝ)/c^((k+1)*p)) := by
  obtain ⟨k,hk,c,C,hc,hC,h⟩ := tau_exponential
  refine ⟨k,hk,c,C,hc,hC,?_⟩
  filter_upwards [h] with N hn p
  apply le_trans _ (mul_le_mul_of_nonneg_right hn (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  have hx := ratio_nonneg k (x+1)
  have hp := by_exp (show 0≤ c*deviationRatio k (x+1)^((↑(k+1:ℕ):ℝ)⁻¹)
    by positivity) ((k+1)*p)
  rw [mul_pow,pow_mul (deviationRatio k (x+1)^((↑(k+1:ℕ):ℝ)⁻¹)) (k+1) p,rpow_inv_natCast_pow hx (by omega)] at hp
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact hp

private theorem half_sum (N : ℕ) :
    (∑ x ∈ range N, (1:ℝ)/√(x+1:ℕ)) ≤ 2*√N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have hq : (1:ℝ)/√(N+1:ℕ) ≤ 2*√(N+1:ℕ) - 2*√N := by
      apply (div_le_iff₀ (by positivity)).mpr
      have hs := sq_sqrt (Nat.cast_nonneg (α:=ℝ) (N+1))
      push_cast at hs ⊢
      nlinarith only [hs,sq_sqrt (Nat.cast_nonneg (α:=ℝ) N),sq_nonneg (√((N:ℝ)+1)-√N)]
    linarith only [hq,ih]

private theorem log_sum (p N : ℕ) :
    (∑ x ∈ range N, (log N-log (x+1:ℕ))^p) ≤ N*(2^(p+1:ℕ)*p.factorial) := by
  apply le_trans (b:=∑ x ∈ range N,
    (2:ℝ)^p*p.factorial*√N * (1/√(x+1:ℕ)))
  · apply sum_le_sum
    intro x hx
    have hp : 0<N := Nat.zero_lt_of_lt (mem_range.mp hx)
    have he := log_le_log (show (0:ℝ)< ↑(x+1:ℕ) by positivity)
      (Nat.cast_le.mpr (show x+1≤N from mem_range.mp hx))
    have hg := by_exp (div_nonneg (sub_nonneg.mpr he) (by norm_num : (0:ℝ)≤2)) p
    rw [exp_half,exp_sub,exp_log (by positivity),exp_log (by positivity),
      sqrt_div (by positivity),div_pow,div_le_iff₀ (by positivity)] at hg
    apply hg.trans_eq
    ring
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (half_sum N) (by positivity)).trans_eq
  rw [pow_succ]
  linear_combination (2:ℝ)^(p+1)*p.factorial * sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)

private theorem combine {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : |z| ≤ a+b) (p : ℕ) : |z|^p ≤ 2^p * (a^p+b^p) := by
  rcases le_total a b with h|h
  · apply (pow_le_pow_left₀ (abs_nonneg _) (show |z|≤2*b by linarith) p).trans
    rw [mul_pow]
    gcongr
    exact le_add_of_nonneg_left (pow_nonneg ha _)
  apply (pow_le_pow_left₀ (abs_nonneg _) (show |z|≤2*a by linarith) p).trans
  rw [mul_pow]
  gcongr
  exact le_add_of_nonneg_right (pow_nonneg hb _)

private theorem single {k N x : ℕ} (hk : 1≤k) (hx : x<N) (p : ℕ) :
    |(tau (x+1):ℝ)-speed*log N|^p ≤
      2^p*((deviationRatio k (x+1))^p*((log N)^(1-1/(k:ℝ)))^p +
        speed^p*(log N-log (x+1:ℕ))^p) := by
  have hl := log_le_log (show (0:ℝ)< ↑(x+1:ℕ) by positivity)
    (Nat.cast_le.mpr (show x+1≤N from hx))
  have he : 0≤1-1/(k:ℝ) := sub_nonneg.mpr
    (div_le_self zero_le_one (show (1:ℝ)≤k by exact_mod_cast hk))
  have hh := mul_le_mul_of_nonneg_left (rpow_le_rpow (log_nat_nonneg _) hl he)
    (ratio_nonneg k (x+1))
  rw [ratio_exact] at hh
  have hm := mul_nonneg speed_pos.le (sub_nonneg.mpr hl)
  rw [←mul_pow,←mul_pow]
  apply combine ((abs_nonneg _).trans hh) hm
  apply abs_le.mpr
  constructor <;> linarith only [hm,hh,le_abs_self ((tau (x+1):ℝ)-speed*log (x+1:ℕ)),
    neg_le_abs ((tau (x+1):ℝ)-speed*log (x+1:ℕ))]

/-- Every fixed absolute moment about the common center has the
same power saving per factor. -/
theorem tau_moments :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ p : ℕ, ∃ B : ℝ, 0<B ∧ ∀ᶠ N : ℕ in atTop,
      (∑ x ∈ range N, |(tau (x+1):ℝ)-speed*log N|^p) ≤
        N*B*((log N)^(1-1/(k:ℝ)))^p := by
  obtain ⟨k,hk,c,C,hc,hC,g⟩ := ratio_moments
  refine ⟨k,hk,?_⟩
  intro p
  let H := (↑((k+1)*p).factorial:ℝ)/c^((k+1)*p)
  let T := (2:ℝ)^(p+1)*p.factorial
  have hH : 0<H := by unfold H;positivity
  have hT : 0<T := by unfold T;positivity
  have hs := speed_pos
  refine ⟨(2:ℝ)^p*(C*H+speed^p*T),by positivity,?_⟩
  filter_upwards [g,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)] with N hN hl
  let w := ((log N)^(1-1/(k:ℝ)))^p
  have hw : 1≤w := one_le_pow₀ (one_le_rpow hl (sub_nonneg.mpr
    (div_le_self zero_le_one (show (1:ℝ)≤k by exact_mod_cast hk))))
  have hh := sum_le_sum (s:=range N) fun x hx => single hk (mem_range.mp hx) p
  rw [←mul_sum,sum_add_distrib,←sum_mul,←mul_sum] at hh
  apply hh.trans
  have h₁ := mul_le_mul_of_nonneg_right (hN p) (zero_le_one.trans hw)
  have h₂ := mul_le_mul_of_nonneg_left ((log_sum p N).trans
    (le_mul_of_one_le_right (by positivity) hw)) (pow_nonneg hs.le p)
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (show (0:ℝ) ≤ 2^p by positivity)).trans_eq (by unfold w H T; ring)

theorem tau_expectation :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ B : ℝ, 0<B ∧ ∀ᶠ N : ℕ in atTop,
      |(∑ x ∈ range N, (tau (x+1):ℝ))/N-speed*log N| ≤ B*(log N)^(1-1/(k:ℝ)) := by
  obtain ⟨k,hk,g⟩ := tau_moments
  obtain ⟨B,hB,h⟩ := g 1
  refine ⟨k,hk,B,hB,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with N hn hN
  simp only [pow_one] at hn
  have hh := (abs_sum_le_sum_abs (fun x => (tau (x+1):ℝ)-speed*log N) (range N)).trans hn
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hh
  have hpos : (0:ℝ)<N := by positivity
  rw [div_sub' hpos.ne',abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
  exact hh.trans_eq (by ring)

#print axioms tau_exponential
#print axioms ratio_moments
#print axioms tau_moments
#print axioms tau_expectation
end Bounds.BasinMean
