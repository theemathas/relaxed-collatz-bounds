import Bounds.BasinPressureDual
import Bounds.RejoinPolynomial

/-!
# Effective pressure and lower-tail asymptotics

All comparison constants are independent of the tilting parameter,
the threshold, the block length and the horizon.
-/
noncomputable section
namespace Bounds.BasinMean
open Real Density Rejoin Finset Filter
open scoped Classical Topology

theorem polynomial : ∃ K : ℝ, 1 ≤ K ∧ PolynomialDomination K := Rejoin.polynomial

theorem laplace :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ θ : ℝ, 0 ≤ θ → ∀ n : ℕ, 0 < n →
      logMoment θ n/n ≤ pressure θ ∧
      pressure θ ≤ logMoment θ n/n + (log K+2*log (n+1:ℝ))/n := by
  obtain ⟨K,hk,h⟩ := polynomial
  exact ⟨K,hk,fun _ ht _ hn => pressure_bound hk h ht hn⟩

theorem laplace_limit {θ : ℝ} (ht : 0 ≤ θ) :
    Tendsto (fun n : ℕ => log (moment n (-θ))/n) atTop (𝓝 (pressure θ)) := by
  obtain ⟨_,hk,h⟩ := polynomial
  exact pressure_limit hk h ht

theorem effective_cdf :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p : ℝ, 0 ≤ p → ∀ n m : ℕ, 0 < n → 0 < m →
      logCDF n ⌊p*n⌋₊/n ≤ envelope p ∧ envelope p ≤
        logCDF n ⌊p*n⌋₊/n + (log K+3*log (m+1:ℝ))/m + 2*m*log 2/n := by
  obtain ⟨K,hk,h⟩ := polynomial
  exact ⟨K,hk,fun _ hp _ _ hn hm => cdf_bound hk h hp hn hm⟩

theorem uniform_cdf {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 ≤ p →
      |logCDF n ⌊p*n⌋₊/n - envelope p| < ε := by
  obtain ⟨K,_,h⟩ := effective_cdf
  obtain ⟨m,hm,h₁⟩ := ((eventually_gt_atTop 0).and
    ((log_error_limit K 3).eventually (gt_mem_nhds (half_pos he)))).exists
  have h₂ := (tendsto_const_nhds (x:=2*m*log 2)).div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,h₂.eventually (gt_mem_nhds (half_pos he))]
    with n hn hs p hp
  obtain ⟨hl,hu⟩ := h p hp n m hn hm
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith only [h₁,hs,hu]

theorem cdf_limit {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun n : ℕ =>
      log (mass (2^n) (fun x => best n x ≤ ⌊p*n⌋₊) / 2^n) / n)
      atTop (𝓝 (envelope p)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [uniform_cdf he] with n hn
  rw [Real.dist_eq,←logCDF_eq]
  exact hn _ hp

#print axioms laplace
#print axioms effective_cdf
#print axioms cdf_limit
end Bounds.BasinMean
