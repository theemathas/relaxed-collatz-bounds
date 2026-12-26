import Bounds.EntropyIndividual

/-!
# A threshold comparison for finite empirical laws

If a test agrees with a Gaussian comparison outside a shrinking strip
around the threshold, it has the limiting Gaussian probability of
the corresponding half-line. The test itself need not be an inequality
in any predetermined statistic.
-/

noncomputable section
namespace Bounds.Track
open Real Finset Filter Normal ProbabilityTheory
open scoped Classical Topology

variable {A B : ℕ → ℕ → ℝ} {N : ℕ} {δ t : ℝ}

def Close (A B : ℕ → ℕ → ℝ) :=
  ∀ δ : ℝ, 0<δ → ∀ᶠ N : ℕ in atTop,
    Density.mass N (fun x => δ < |A N x-B N x|) ≤ N*δ

theorem phases (hn : 0<N) (hδ : 0<δ)
    (h : Density.mass N (fun x => δ < |A N x-B N x|) ≤ N*δ) (t : ℝ) :
    dist ((∑ i ∈ range N, phase t (A N i))/(N:ℂ))
      ((∑ i ∈ range N, phase t (B N i))/(N:ℂ)) ≤ (2*|t|+2)*δ := by
  let P := fun i => δ < |A N i-B N i|
  have he (i : ℕ) :
      ‖phase t (A N i)-phase t (B N i)‖ ≤ 2*|t| * δ+2*(if P i then (1:ℝ) else 0) := by
    by_cases hp : P i
    · rw [if_pos hp,mul_one]
      apply (norm_sub_le ..).trans
      rw [modulus,modulus]
      linarith only [mul_nonneg (abs_nonneg t) hδ.le]
    rw [if_neg hp,mul_zero,add_zero]
    exact (phase_dist ..).trans (mul_le_mul_of_nonneg_left (le_of_not_gt hp) (by positivity))
  rw [dist_eq_norm,←sub_div,norm_div,Complex.norm_natCast,←sum_sub_distrib,
    div_le_iff₀ (Nat.cast_pos.mpr hn)]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum fun i _ => he i).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum,←Density.mass_eq]
  unfold P
  linarith only [h]

theorem Close.clt (h : Close A B) (hc : ArrayCLT A) : ArrayCLT B := by
  intro t
  apply (hc t).congr_dist
  apply Metric.tendsto_nhds.mpr
  intro η he
  let δ := η/(4*|t|+4)
  have hδ : 0<δ := by unfold δ;positivity
  have hh : (2*|t|+2)*δ=η/2 := by unfold δ;field_simp;ring
  filter_upwards [h δ hδ,eventually_gt_atTop 0] with N hn hp
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact (phases hp hδ hn t).trans_lt (hh.trans_lt (half_lt_self he))

def Matches (p : Prop) (b t δ : ℝ) :=
  (b ≤ t-δ → p) ∧ (p → b≤t+δ)

def clip (p : Prop) (b t δ : ℝ) :=
  if p then min b t else max b (t+δ)

theorem clip_test {p : Prop} {b : ℝ} (hδ : 0<δ) : clip p b t δ ≤ t ↔ p := by
  by_cases hp : p
  · exact iff_of_true (by rw [clip,if_pos hp];exact min_le_right ..) hp
  rw [clip,if_neg hp]
  refine iff_of_false (not_le.mpr ?_) hp
  exact (lt_add_of_pos_right t hδ).trans_le (le_max_right ..)

theorem clip_close {p : Prop} {b ε : ℝ} (hδ : 0≤δ) (he : ε ≤ δ)
    (h : Matches p b t δ) : |b-clip p b t ε| ≤ 2*δ := by
  rw [clip]
  by_cases hp : p
  · rw [if_pos hp,abs_of_nonneg (sub_nonneg.mpr (min_le_left ..))]
    rcases le_total b t with hm|hm
    · rw [min_eq_left hm];linarith only [hδ]
    rw [min_eq_right hm]
    linarith only [h.2 hp,hδ]
  rw [if_neg hp,abs_of_nonpos (sub_nonpos.mpr (le_max_left ..)),neg_sub]
  apply sub_le_iff_le_add.mpr
  exact max_le (by linarith only [hδ])
    (by linarith only [he,lt_of_not_ge (mt h.1 hp)])

theorem cdf {P : ℕ → ℕ → Prop} (hc : ArrayCLT A)
    (h : ∀ δ : ℝ, 0<δ → ∀ᶠ N : ℕ in atTop,
      Density.mass N (fun x => ¬Matches (P N x) (A N x) t δ) ≤ N*δ) :
    Tendsto (fun N : ℕ => Density.mass N (P N) / N) atTop
      (𝓝 ((gaussianReal 0 variance).real (Set.Iic t))) := by
  let B (N x : ℕ) := clip (P N x) (A N x) t (1/N)
  have hb : Close A B := by
    intro δ hδ
    have he : Tendsto (fun N : ℕ => (1:ℝ)/N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hh := half_pos hδ
    filter_upwards [h (δ/2) hh,he.eventually (gt_mem_nhds hh)] with N hn hp
    apply le_trans (Density.mass_mono le_rfl ?_) (hn.trans
      (mul_le_mul_of_nonneg_left (half_le_self hδ.le) (Nat.cast_nonneg _)))
    intro x _ hx hm
    exact hx.not_ge ((clip_close hh.le (le_of_lt hp) hm).trans_eq (by ring))
  apply ((hb.clt hc).cdf t).congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  have he : (fun i => B N i ≤ t) = P N := funext fun i => propext
    (clip_test (by positivity : 0<(1:ℝ)/N))
  rw [he]

#print axioms cdf
end Bounds.Track
