import Bounds.BasinPressureLimit
import Bounds.BasinAveragedRate
import Bounds.BasinMeanMGF
import Bounds.RejoinAverage

/-!
# Quantitative right derivative of the Laplace pressure

Use the all-prefix bias estimate on a block of length
ceil(θ^(-1/(1+δ))). The error from the conditional mean is then
comparable with the Taylor error. Passing to the pressure costs
nothing further because the mean estimate is uniform in the prefix.
-/
noncomputable section
namespace Bounds.BasinMean
open Real Density Filter
open scoped Classical Topology

variable {θ K δ D η p u : ℝ} {m n : ℕ}

theorem mean_tilt (ht : 0 ≤ θ) (n : ℕ) :
    -θ*mean n ≤ logMoment θ n := by
  let Y := fun x => -θ*best n x
  have hY : avg n Y = -θ*mean n := avg_mul ..
  have h := avg_mono n (fun x => add_one_le_exp (Y x-(-θ*mean n)))
  simp only [avg_plus,avg_sub,avg_const,hY,sub_self,zero_add,exp_sub] at h
  have h₁ : 1 ≤ moment n (-θ) / exp (-θ*mean n) := by
    simpa only [div_eq_mul_inv,avg_mul',Y,moment] using h
  rw [logMoment,←exp_le_exp,exp_log (positive ht n)]
  exact (one_le_div (exp_pos _)).mp h₁

theorem pressure_tangent (ht : 0 < θ) : -θ*μ ≤ pressure θ := by
  by_contra! hh
  obtain ⟨n,hn,h⟩ := μ_test (p:=-pressure θ/θ)
    ((lt_div_iff₀ ht).mpr (by linarith only [hh]))
  have h₁ := (div_le_iff₀ (show (0:ℝ)<n by positivity)).mp (logMoment_le ht.le hn)
  rw [div_mul_eq_mul_div,lt_div_iff₀ ht] at h
  linarith only [h,h₁,mean_tilt ht.le n]

theorem pressure_block (hk : 1 ≤ K) (ht : 0 < θ) (hm : 0 < m)
    (hu : 0 < u) (hu' : u ≤ 1) (he : θ*m=u)
    (hs : ∀ i d : ℕ, d < 2^i → |avg m (inc i m d)| ≤ 10*K*(u*m)) :
    pressure θ + θ*μ ≤ (10*K+1)*θ*u := by
  have h₁ := (laplace_limit ht.le).add_const (θ*μ)
  have h₂ := (tendsto_const_nhds (x:=u)).div_atTop tendsto_natCast_atTop_atTop
  have h₃ := h₂.const_add ((10*K+1)*θ*u)
  rw [add_zero] at h₃
  apply le_of_tendsto_of_tendsto h₁ h₃
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ha := mgf_of_mean hk hm hu hu' hs (s:=-θ) (by rw [abs_neg,abs_of_pos ht,he]) n
  rw [abs_neg,abs_of_pos ht] at ha
  have hb : avg n (fun x => exp (-θ*score n x)) =
      exp (θ*μ*n) * moment n (-θ) := by
    simp_rw [score,show ∀ z : ℝ, -θ*(z-μ*n)=θ*μ*n + -θ*z from fun _ => by ring,exp_add]
    rw [avg_mul,moment]
  rw [hb] at ha
  have hh := log_le_log (mul_pos (exp_pos _) (positive ht.le _)) ha
  rw [log_mul (exp_pos _).ne' (positive ht.le _).ne',log_exp,log_exp] at hh
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<n by positivity)
  rw [add_mul,add_mul,div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]
  linarith only [hh]

private theorem tilt_scale (hδ : 0 < δ) (ht : 0 < θ)
    (hb : 1/(1+δ) = p) (heta : η = 1-p)
    (hsmall : θ^η ≤ 1/2) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ)^(-δ) ≤ θ*m ∧ θ*m ≤ 2*θ^η := by
  have hp : 0 < p := hb ▸ by positivity
  have he : 0 < η := by
    rw [heta,←hb,sub_pos,div_lt_one (by positivity)]
    linarith
  have h₁ : θ < 1 := by
    by_contra! h
    linarith only [hsmall,one_le_rpow h he.le]
  let m := ⌈θ^(-p)⌉₊
  have hl : θ^(-p) ≤ (m:ℝ) := Nat.le_ceil _
  have hl' : (1:ℝ) ≤ θ^(-p) := one_le_rpow_of_pos_of_le_one_of_nonpos ht h₁.le (by linarith)
  have hm : 0 < m := Nat.cast_pos (α:=ℝ) |>.mp (zero_lt_one.trans_le (hl'.trans hl))
  have hh : (m:ℝ) ≤ 2*θ^(-p) := by
    linarith only [hl',Nat.ceil_lt_add_one (by positivity : 0 ≤ θ^(-p))]
  have heq : θ^η = θ*θ^(-p) := by
    rw [heta,sub_eq_add_neg,rpow_add ht,rpow_one]
  refine ⟨m,hm,?_,by rw [heq];linarith only [mul_le_mul_of_nonneg_left hh ht.le]⟩
  have hs := rpow_le_rpow_of_nonpos (by positivity : 0 < θ^(-p)) hl (neg_nonpos.mpr hδ.le)
  have hid : -p * -δ = η := by
    have ha := (div_eq_iff (by positivity : 1+δ ≠ 0)).mp hb
    linarith only [ha,heta]
  rw [←rpow_mul ht.le,hid,heq] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left hl ht.le)

theorem pressure_growth :
    ∃ D η : ℝ, 1 ≤ D ∧ 0 < η ∧
      ∀ θ : ℝ, 0 < θ → 0 ≤ pressure θ + θ*μ ∧ pressure θ + θ*μ ≤ D*θ^(1+η) := by
  obtain ⟨δ,K,hδ,hK,h⟩ := rates Rejoin.averaged
  let p := 1/(1+δ)
  let η := 1-p
  have he : 0 < η := by
    unfold η p
    rw [sub_pos,div_lt_one (by positivity)]
    linarith
  let D := 2*(10*(K+1)+1)
  have hD : 1 ≤ D := by unfold D;linarith
  refine ⟨D,η,hD,he,?_⟩
  intro θ ht
  refine ⟨by linarith only [pressure_tangent ht],?_⟩
  rw [rpow_add ht,rpow_one]
  rcases le_or_gt (θ^η) (1/2) with hs|hs
  · obtain ⟨m,hm,h₁,h₂⟩ := tilt_scale hδ ht (show 1/(1+δ)=p from rfl) (η:=η) rfl hs
    have hu : θ*m ≤ 1 := by linarith only [hs,h₂]
    have hi (i d : ℕ) (hd : d < 2^i) : |avg m (inc i m d)| ≤ 10*(K+1)*(θ*m*m) := by
      apply (h m hm i d hd).trans
      rw [show 1-δ=(-δ)+1 by ring,rpow_add (by positivity),rpow_one]
      exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h₁ (by positivity))
        (by positivity) (by positivity)
    have hp : 1 ≤ K+1 := by linarith
    apply (pressure_block hp ht hm (by positivity) hu rfl hi).trans
    unfold D
    linarith only [mul_le_mul_of_nonneg_left h₂
      (show 0 ≤ (10*(K+1)+1)*θ by positivity)]
  have h₁ := mul_le_mul_of_nonneg_left hs.le ht.le
  linarith only [pressure_nonpos ht.le,h₁,le_mul_of_one_le_left (by positivity : 0 ≤ θ*θ^η) hD,
    mul_le_mul_of_nonneg_left μ_half ht.le]

theorem envelope_negative :
    ∃ c α : ℝ, 0 < c ∧ 1 < α ∧
      ∀ p : ℝ, 0 ≤ p → p < μ → envelope p ≤ -c*(μ-p)^α := by
  obtain ⟨D,η,hD,hη,h⟩ := pressure_growth
  have hD' := zero_lt_one.trans_le hD
  let c := 1/((2*D)^(η⁻¹)*2)
  refine ⟨c,η⁻¹+1,by unfold c;positivity,by simpa using inv_pos.mpr hη,?_⟩
  intro p hp hp'
  let θ := ((μ-p)/(2*D))^(η⁻¹)
  have ht := sub_pos.mpr hp'
  have hθ : 0 < θ := by unfold θ;positivity
  have h₁ := (h θ hθ).2
  rw [rpow_add hθ,rpow_one,
    show θ^η=(μ-p)/(2*D) by unfold θ;exact rpow_inv_rpow (by positivity) hη.ne'] at h₁
  have h₂ : D*(θ*((μ-p)/(2*D))) = θ*(μ-p)/2 := by field_simp
  rw [h₂] at h₁
  have h₃ : c*(μ-p)^(η⁻¹+1) = θ*(μ-p)/2 := by
    unfold c θ
    rw [div_rpow ht.le (by positivity),rpow_add ht,rpow_one]
    field_simp
  rw [neg_mul,h₃]
  linarith only [h₁,envelope_le hp hθ.le]

theorem moderate :
    ∃ c α : ℝ, 0 < c ∧ 1 < α ∧
      ∀ p : ℝ, 0 ≤ p → p < μ → ∀ n : ℕ, 0 < n →
        mass (2^n) (fun x => best n x ≤ ⌊p*n⌋₊) / 2^n ≤ exp (-c*(μ-p)^α*n) := by
  obtain ⟨c,α,hc,ha,h⟩ := envelope_negative
  refine ⟨c,α,hc,ha,?_⟩
  intro p hp hp' n hn
  have h₁ := logCDF_upper hp hn
  rw [logCDF_eq] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (h p hp hp') (Nat.cast_nonneg (α:=ℝ) n)
  have ht : 0 < mass (2^n) (fun x => best n x ≤ ⌊p*n⌋₊) := low_pos n _
  rw [←log_le_log_iff (div_pos ht (by positivity)) (exp_pos _),log_exp]
  linarith only [h₁,h₂]

#print axioms moderate

end Bounds.BasinMean
