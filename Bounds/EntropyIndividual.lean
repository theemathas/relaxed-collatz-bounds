import Bounds.EntropyCDF
import Bounds.LadderNormalGaussian

/-! The same policy Gaussian limits on the positive interval with the
clock measured relative to each individual input. -/
noncomputable section
namespace Bounds.Normal
open Real Finset Filter Variable ProbabilityTheory
open scoped Topology Classical

theorem ArrayCLT.shift {A : ℕ → ℕ → ℝ} (h : ArrayCLT A) :
    ArrayCLT (fun N i => A N (i+1)) := by
  intro t
  apply (h t).congr_dist
  have hu : Tendsto (fun N : ℕ => 2/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => dist_nonneg)
  refine Eventually.of_forall fun N => ?_
  change dist ((∑ i ∈ range N, phase t (A N i))/(N:ℂ))
    ((∑ i ∈ range N, phase t (A N (i+1)))/(N:ℂ)) ≤ _
  have he : (∑ i ∈ range N, phase t (A N i)) - (∑ i ∈ range N, phase t (A N (i+1))) =
      phase t (A N 0) - phase t (A N N) := by
    rw [sub_eq_sub_iff_add_eq_add,←sum_range_succ, sum_range_succ',add_comm]
  rw [dist_eq_norm,←sub_div,he,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right
    ((norm_sub_le ..).trans (by rw [modulus,modulus];norm_num)) (by positivity)

/-- An average absolute perturbation tending to zero preserves the law. -/
theorem ArrayCLT.near {A B : ℕ → ℕ → ℝ} (h : ArrayCLT A)
    (hd : Tendsto (fun N : ℕ => (∑ x ∈ range N, |A N x-B N x|)/(N:ℝ)) atTop (𝓝 0)) :
    ArrayCLT B := by
  intro t
  apply (h t).congr_dist
  have hu := hd.const_mul (2*|t|)
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => dist_nonneg)
  refine Eventually.of_forall fun N => ?_
  change dist ((∑ i ∈ range N, phase t (A N i))/(N:ℂ))
    ((∑ i ∈ range N, phase t (B N i))/(N:ℂ)) ≤ _
  rw [dist_eq_norm,←sub_div,norm_div,Complex.norm_natCast,←mul_div_assoc,
    ←sum_sub_distrib,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (norm_sum_le ..).trans (sum_le_sum fun _ _ => phase_dist ..)

private theorem log_change (N : ℕ) :
    (∑ i ∈ range N, (log N-log (i+1:ℕ))) ≤ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : (N:ℝ)*(log (N+1:ℕ)-log N) ≤ 1 := by
      rcases Nat.eq_zero_or_pos N with rfl|hn
      · norm_num
      have hu := log_le_sub_one_of_pos (by positivity : (0:ℝ)<(N+1:ℕ)/(N:ℝ))
      rw [log_div (by positivity) (by positivity)] at hu
      apply (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) N)).trans
      field_simp
      push_cast
      linarith
    rw [sum_range_succ,sub_self,add_zero]
    simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at ih ⊢
    push_cast at *
    linarith only [ih,h]

private def shifted (f : ℕ → ℕ) (t : ℝ) (N i : ℕ) : ℝ :=
  t + ((f (i+1):ℝ) - rate*log (i+1:ℕ) - t*√(log (i+1:ℕ))) / √(log N)

private theorem diff (f : ℕ → ℕ) (t : ℝ) {N i : ℕ} (hi : i<N) (hn : 1 ≤ √(log N)) :
    |normalized f N (i+1) - shifted f t N i| ≤
      (rate+|t|)*(log N-log (i+1:ℕ))/√(log N) := by
  have hl := log_le_log (by positivity : (0:ℝ)< ↑(i+1:ℕ))
    (Nat.cast_le.mpr (show i+1≤N from hi))
  have hr := sqrt_le_sqrt hl
  have hm : √(log N)-√(log (i+1:ℕ)) ≤ log N-log (i+1:ℕ) := by
    have h₁ := Density.log_nat_nonneg N
    have h₂ := Density.log_nat_nonneg (i+1)
    have ha : 1 ≤ √(log N)+√(log (i+1:ℕ)) :=
      hn.trans (le_add_of_nonneg_right (sqrt_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr),
      sq_sqrt h₁,sq_sqrt h₂]
  have he : normalized f N (i+1) - shifted f t N i =
      -(rate*(log N-log (i+1:ℕ)) + t*(√(log N)-√(log (i+1:ℕ)))) / √(log N) := by
    unfold normalized shifted
    have hh : 0 < √(log N) := by linarith
    field_simp
    ring
  rw [he,abs_div,abs_neg,abs_of_nonneg (sqrt_nonneg _),add_mul]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_pos rate_pos,abs_of_nonneg (sub_nonneg.mpr hl),
    abs_of_nonneg (sub_nonneg.mpr hr)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (abs_nonneg _))

private theorem shifted_limit {f : ℕ → ℕ} (h : CLT f) (t : ℝ) :
    ArrayCLT (shifted f t) := by
  apply h.array.shift.near
  have hu : Tendsto (fun N : ℕ => (rate+|t|)/√(log N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop root_log
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun N => div_nonneg
      (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  filter_upwards [root_log.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with N hn hN
  rw [div_le_iff₀ (Nat.cast_pos.mpr hN)]
  apply (sum_le_sum (s:=range N) fun i hi => diff f t (mem_range.mp hi) hn).trans
  have hp := rate_pos
  simp only [div_eq_mul_inv,←sum_mul,←mul_sum]
  rw [mul_right_comm (rate+|t|) (√(log N))⁻¹]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (log_change N) (by positivity))
    (by positivity)

/-- Sampling 1 through N, use the individual center and scale. -/
theorem CLT.individual {f : ℕ → ℕ} (h : CLT f) (t : ℝ) :
    Tendsto (fun N : ℕ => Density.mass N (fun i =>
      (f (i+1):ℝ) ≤ rate*log (i+1:ℕ)+t*√(log (i+1:ℕ))) / N)
      atTop (𝓝 ((gaussianReal 0 variance).real (Set.Iic t))) := by
  apply ((shifted_limit h t).cdf t).congr'
  filter_upwards [root_log.eventually (eventually_gt_atTop 0)] with N hn
  have he (i : ℕ) : shifted f t N i ≤ t ↔
      (f (i+1):ℝ) ≤ rate*log (i+1:ℕ)+t*√(log (i+1:ℕ)) := by
    rw [shifted,add_le_iff_nonpos_right,div_le_iff₀ hn,zero_mul]
    constructor <;> intro h' <;> linarith only [h']
  rw [show (fun i => shifted f t N i ≤ t) = _ from funext (fun i => propext (he i))]

theorem policy_cdf : ∃ R C, 0<R ∧ 0<C ∧ Plan.Policy R C ∧
    ∀ f : ℕ → ℕ, f = Plan.clock R ∨ f = Plan.duration R → ∀ t : ℝ,
    Tendsto (fun N : ℕ => Density.mass N (fun i =>
      (f (i+1):ℝ) ≤ rate*log (i+1:ℕ)+t*√(log (i+1:ℕ))) / N)
      atTop (𝓝 ((gaussianReal 0 variance).real (Set.Iic t))) := by
  obtain ⟨R,C,hr,hc,p,hq,hd⟩ := gaussian
  refine ⟨R,C,hr,hc,p,?_⟩
  rintro _ (rfl|rfl)
  · exact hq.individual
  exact hd.individual

#print axioms CLT.individual
#print axioms policy_cdf
end Bounds.Normal
