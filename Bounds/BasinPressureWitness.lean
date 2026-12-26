import Bounds.BasinPressureSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Lower certificates for the finite-horizon speed

Once an admissible polynomial comparison constant K is fixed, a
single sequence of finite-pressure tests increases in accuracy
to the optimal mean slope. No monotonicity in sample size is used.
-/
noncomputable section
namespace Bounds.BasinMean
open Real Density Filter
open scoped Classical Topology

def witness (K : ℝ) (n : ℕ) :=
  -(logMoment (1/n) (n*n) + (log K + 2*log ((n:ℝ)*n+1))) / n

variable {K p : ℝ} {n : ℕ}

theorem pressure_zero : pressure 0 = 0 := by
  apply le_antisymm (pressure_nonpos le_rfl)
  simpa [logMoment,moment_zero] using logMoment_le (show (0:ℝ) ≤ 0 from le_rfl) Nat.one_pos

theorem envelope_zero (hp : μ ≤ p) : envelope p = 0 := by
  apply le_antisymm (envelope_nonpos (μ_nonneg.trans hp))
  letI : Nonempty (Set.Ici (0:ℝ)) := ⟨⟨0,show (0:ℝ) ≤ 0 from le_rfl⟩⟩
  apply le_ciInf
  intro θ
  rcases eq_or_lt_of_le (show 0 ≤ θ.val from θ.property) with he|he
  · rw [←he,pressure_zero]
    norm_num
  linarith only [pressure_tangent he,mul_le_mul_of_nonneg_left hp he.le]

theorem negative_iff (hp : 0 ≤ p) : envelope p < 0 ↔ p < μ := by
  constructor
  · intro h
    exact lt_of_not_ge (fun h' => ne_of_lt h (envelope_zero h'))
  intro h
  obtain ⟨c,α,hc,ha,h₁⟩ := envelope_negative
  have hp' := sub_pos.mpr h
  exact (h₁ _ hp h).trans_lt (mul_neg_of_neg_of_pos (by linarith) (by positivity))

theorem right_slope : Tendsto (fun θ : ℝ => pressure θ/θ) (𝓝[>] 0) (𝓝 (-μ)) := by
  obtain ⟨D,η,_,hη,h⟩ := pressure_growth
  have ht : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu := ((ht.rpow_const (Or.inr hη.le)).const_mul D).const_add (-μ)
  rw [zero_rpow hη.ne',mul_zero,add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hp : 0 < θ := hθ
    rw [le_div_iff₀ hp]
    linarith only [(h θ hp).1]
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hp : 0 < θ := hθ
  have he := (h θ hp).2
  rw [rpow_add hp,rpow_one] at he
  rw [div_le_iff₀ hp]
  linarith only [he]

theorem witness_le (hk : 1 ≤ K) (h : PolynomialDomination K) (hn : 0 < n) :
    witness K n ≤ μ := by
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have ht : (0:ℝ) < 1/n := by positivity
  have ha := (pressure_tangent ht).trans (pressure_bound hk h ht.le (n:=n*n) (by positivity)).2
  rw [Nat.cast_mul,←add_div,le_div_iff₀ (by positivity)] at ha
  have he : -(1/(n:ℝ))*μ*(n*n) = -(μ*n) := by field_simp
  rw [he] at ha
  rw [witness,div_le_iff₀ hx]
  linarith only [ha]

private theorem witness_error {D η : ℝ} (hn : 0 < n)
    (hd : pressure (1/n) + 1/n*μ ≤ D*(1/n)^(1+η)) :
    μ ≤ witness K n + ((log K + 4*log (n+1:ℝ))/n + D*(1/n)^η) := by
  have hx : (0:ℝ) < n := by positivity
  have ht : (0:ℝ) < 1/n := by positivity
  have hs := logMoment_le ht.le (n:=n*n) (by positivity)
  rw [rpow_add ht,rpow_one] at hd
  rw [Nat.cast_mul,div_le_iff₀ (by positivity)] at hs
  have hl := log_le_log (by positivity : 0 < (n:ℝ)*n+1)
    (show (n:ℝ)*n+1 ≤ ((n:ℝ)+1)^2 by nlinarith)
  rw [log_pow] at hl
  norm_num at hl
  have h₀ : pressure (1/n)*(n*n)+μ*n ≤ D*(1/n)^η*n := by
    have h := mul_le_mul_of_nonneg_right hd (mul_nonneg hx.le hx.le)
    rw [add_mul,show (1/(n:ℝ)*μ)*(n*n)=μ*n by field_simp,
      show D*(1/(n:ℝ)*(1/n)^η)*(n*n)=D*(1/n)^η*n by field_simp] at h
    exact h
  unfold witness
  apply le_of_mul_le_mul_right _ hx
  rw [add_mul,add_mul,div_mul_cancel₀ _ hx.ne',div_mul_cancel₀ _ hx.ne']
  linarith only [h₀,hl,hs]

theorem witness_bounds (hk : 1 ≤ K) (h : PolynomialDomination K) :
    ∃ D η : ℝ, 1 ≤ D ∧ 0 < η ∧ ∀ n : ℕ, 0 < n →
      witness K n ≤ μ ∧ μ ≤ witness K n + ((log K+4*log (n+1:ℝ))/n + D*(1/n)^η) := by
  obtain ⟨D,η,hD,hη,hg⟩ := pressure_growth
  exact ⟨D,η,hD,hη,fun n hn => ⟨witness_le hk h hn,
    witness_error hn (hg _ (by positivity)).2⟩⟩

theorem witness_limit (hk : 1 ≤ K) (h : PolynomialDomination K) :
    Tendsto (witness K) atTop (𝓝 μ) := by
  obtain ⟨D,η,hD,hη,h₁⟩ := witness_bounds hk h
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have hu := (ht.rpow_const (Or.inr hη.le)).const_mul D
  have h₂ := (tendsto_const_nhds (x:=μ)).sub ((log_error_limit K 4).add hu)
  rw [zero_rpow hη.ne',mul_zero,zero_add,sub_zero] at h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn using sub_le_iff_le_add.mpr (h₁ n hn).2
  filter_upwards [eventually_gt_atTop 0] with n hn using (h₁ n hn).1

theorem witness_iff (hk : 1 ≤ K) (h : PolynomialDomination K) :
    p < μ ↔ ∃ n : ℕ, 0 < n ∧ p < witness K n := by
  refine ⟨fun hp => ?_,?_⟩
  · exact ((eventually_gt_atTop 0).and ((witness_limit hk h).eventually (lt_mem_nhds hp))).exists
  rintro ⟨n,hn,hp⟩
  exact hp.trans_le (witness_le hk h hn)

theorem certificates :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p : ℝ, p < μ ↔ ∃ n : ℕ, 0 < n ∧ p < witness K n := by
  obtain ⟨K,hk,h⟩ := polynomial
  exact ⟨K,hk,fun _ => witness_iff hk h⟩

#print axioms negative_iff
#print axioms certificates
end Bounds.BasinMean
