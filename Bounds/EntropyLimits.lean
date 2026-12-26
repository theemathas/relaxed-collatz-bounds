import Bounds.LadderCap
import Bounds.OrdinaryPower

/-! Natural density on positive integers for input-dependent targets and caps.
Only convergence to infinity is required. -/
noncomputable section
namespace Bounds.Limits
open Real Filter Density
open scoped Classical Topology

/-- Vanishing relative frequency among 1, …, N. -/
def Negligible (P : ℕ → Prop) : Prop :=
  Tendsto (fun N : ℕ => mass (N+1) (fun x => 0 < x ∧ P x) / N) atTop (𝓝 0)

private theorem negligible {P : ℕ → Prop} (h : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
    ∀ N : ℕ, 0 < N → mass (N+1) (fun x => 0 < x ∧ P x) ≤ M + ε*N) :
    Negligible P := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hh : 0 < ε/2 := by positivity
  obtain ⟨M,hM⟩ := h (ε/2) hh
  have hlim : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (eventually_gt_atTop (M/(ε/2)))]
    with N hn hm
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (mass_nonneg _ _) hn'.le),
    div_lt_iff₀ hn']
  exact (hM N hn).trans_lt (by linarith only [(div_lt_iff₀ hh).mp hm])

private theorem threshold {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) (K : ℝ) :
    ∃ z : ℕ, 1 ≤ z ∧ K*exp (-c*z) < ε := by
  have hlim : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (tendsto_exp_atBot.comp (hlim.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul K
  rw [mul_zero] at h
  exact ((eventually_ge_atTop 1).and (h.eventually (gt_mem_nhds he))).exists

theorem negligible_iff (P : ℕ → Prop) : Negligible P ↔ ZeroDensity P := by
  have h (N : ℕ) : mass (N+1) (fun x => 0 < x ∧ P x) =
      ((Finset.Icc 1 N).filter P).card := by
    unfold mass
    congr 2
    ext x
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
    by_cases hp : P x <;> simp [hp]
    omega
  unfold Negligible ZeroDensity
  simp only [h]

/-- Freeze a barrier, ignoring an initial segment whose length can depend on it. -/
theorem transfer {P : ℕ → Prop} {Q : ℕ → ℕ → Prop} {a K : ℝ} (ha : 0 < a)
    (h : ∀ z N : ℕ, 1 ≤ z → mass N (fun x => ¬Q z x) ≤ (N:ℝ)*K*exp (-a*z))
    (hp : ∀ z : ℕ, 1 ≤ z → ∀ᶠ x : ℕ in atTop, Q z x → P x) :
    ZeroDensity (fun x => ¬P x) := by
  rw [←negligible_iff]
  apply negligible
  intro ε he
  obtain ⟨z,hz,hze⟩ := threshold ha (half_pos he) K
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hp z hz)
  refine ⟨M,fun N hn => ?_⟩
  refine le_trans (mass_mono le_rfl ?_) ((mass_or (N+1) (fun x => x < M) _).trans
    (add_le_add (mass_small _ _) ((h z (N+1) hz).trans ?_)))
  · exact fun x _ hx => or_iff_not_imp_left.mpr fun hm => mt (hM x (le_of_not_gt hm)) hx.2
  · have hn' : (↑(N+1:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (show N+1 ≤ 2*N by omega)
    rw [mul_assoc]
    linarith only [mul_le_mul_of_nonneg_left hze.le (Nat.cast_nonneg (α:=ℝ) (N+1)),
      mul_le_mul_of_nonneg_left hn' he.le]

/-- Every divergence rate works in the individual ordinary time window. -/
theorem ordinary {C : ℝ} (hc : benchmark < C) {f : ℕ → ℝ}
    (hf : Tendsto f atTop atTop) :
    Negligible (fun x => ¬ ∃ t : ℕ, log x / 20 ≤ t ∧ (t:ℝ) ≤ C*log x ∧
      (Prefix.ordinary^[t] x : ℝ) ≤ f x) := by
  obtain ⟨c,K,ht,_,h⟩ := Ordinary.visit_power hc
  apply negligible
  intro ε he
  obtain ⟨z,_,hz⟩ := threshold ht he K
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hf.eventually (eventually_ge_atTop ((2:ℝ)^z)))
  refine ⟨M,fun N _ => ?_⟩
  refine le_trans (mass_mono le_rfl ?_) ((mass_or (N+1) (fun x => x < M)
    (fun x => ¬ Resample.Meets C z x)).trans (add_le_add (mass_small _ _) ?_))
  · intro x _ hx
    refine or_iff_not_imp_left.mpr fun hm ⟨t,ht₁,ht₂,ht₃⟩ => hx.2
      ⟨t,ht₁,ht₂,le_trans ?_ (hM x (le_of_not_gt hm))⟩
    exact_mod_cast ht₃
  · apply (h z N).trans
    linarith only [mul_le_mul_of_nonneg_right hz.le (Nat.cast_nonneg (α:=ℝ) N)]

/-- On one set of natural density one, all caps between E(x) and log x
simultaneously give savings of order √(F log x). -/
theorem caps : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ E : ℕ → ℝ, Tendsto E atTop atTop →
    Negligible (fun x => ∃ F : ℝ, E x ≤ F ∧ F ≤ log x ∧ ¬ Cap.Both c C F x) := by
  obtain ⟨c,C,K,hc,hC,hK,h⟩ := Cap.bounds
  refine ⟨c,C,hc,hC,fun E hE => negligible ?_⟩
  intro ε he
  obtain ⟨z,hz,hze⟩ := threshold hc (half_pos he) K
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hE.eventually (eventually_ge_atTop ((z:ℝ)^2)))
  refine ⟨M,fun N hn => ?_⟩
  have hz' : 1 ≤ (z:ℝ) := by exact_mod_cast hz
  have hb := h (N+1) ((z:ℝ)^2) (one_le_pow₀ hz')
  rw [Real.sqrt_sq (Nat.cast_nonneg _)] at hb
  refine le_trans (mass_mono le_rfl ?_) ((mass_or (N+1) (fun x => x < M) _).trans
    (add_le_add (mass_small _ _) (hb.trans ?_)))
  · rintro x hx ⟨hx₀,F,hF,hF',hnF⟩
    exact or_iff_not_imp_left.mpr fun hm => ⟨F,(hM x (le_of_not_gt hm)).trans hF,
      hF'.trans (log_le_log (by positivity) (by exact_mod_cast hx.le)),hnF⟩
  · have hn' : (↑(N+1:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (show N+1 ≤ 2*N by omega)
    calc
      _ ≤ 2*N*(K*exp (-c*z)) := by
        rw [mul_assoc]
        gcongr
      _ ≤ 2*N*(ε/2) := by gcongr
      _ = _ := by ring

#print axioms ordinary
#print axioms caps
end Bounds.Limits
