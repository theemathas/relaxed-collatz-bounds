import Bounds.WideCheck
import Bounds.WideScale

/-! A power tail in all ternary classes up to arbitrary fixed powers,
for thresholds at least a sufficiently large power of the logarithm. -/
noncomputable section
namespace Bounds.Wide
open Real Filter Density

variable {C : ℝ}

lemma trivial {A K M d z : ℕ} (hc : 0 < C) (ha : A ≤ K*M) (hd : d ≤ 3^A)
    (hz : (2*K+1)*M ≤ z) :
    mass (2^M) (fun x => miss C z (3^A*x+d)) = 0 := by
  apply mass_zero
  intro x hx hn
  have hy := (Nat.add_le_add_left hd (3^A*x)).trans
    (show 3^A*x + 3^A ≤ 3^A*2^M by rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left _ hx)
  refine hn ⟨0,?_,?_⟩
  · rw [Nat.cast_zero]
    apply mul_nonneg hc.le
    rcases (3^A*x+d).eq_zero_or_pos with h|h
    · simp [h]
    exact log_nonneg (by exact_mod_cast h)
  change 3^A*x+d ≤ 2^z
  apply hy.trans
  apply le_trans (b:=(2^2)^A * 2^M)
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  rw [←pow_mul,←pow_add]
  rw [add_mul,mul_assoc,one_mul] at hz
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem major (K : ℕ) (hc : benchmark < C) :
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ ∀ᶠ M : ℕ in atTop, ∀ A d z : ℕ,
      A ≤ K*M → d ≤ 3^A → D*log M ≤ z →
      mass (2^M) (fun x => miss C z (3^A*x+d)) ≤ (2:ℝ)^M * exp (-c*z) := by
  obtain ⟨δ,hδ,hp⟩ := choose_margin hc
  have hC := benchmark_pos.trans hc
  obtain ⟨J,hJ⟩ := clock K hC
  let W := 20*(2*K+1)
  have hw : 2 ≤ W := by unfold W; omega
  have hw' : 0 < W := by omega
  let c := δ^2/2/2
  have hc' : 0<c := by unfold c; positivity
  obtain ⟨D,hD,hs⟩ := slack J W hw hc' (C*log 2)
  refine ⟨D,c/(2*W),hD,by positivity,?_⟩
  filter_upwards [hs,eventually_ge_atTop 100,Roth.separate (J+K+1)] with M hm hn hr
  intro A d z ha hd hz
  by_cases ht : (2*K+1)*M ≤ z
  · rw [trivial hC ha hd ht]; positivity
  obtain ⟨hl,hu,hh,hT,he⟩ := hm z hz
  let h := z/W
  have h₂ : h ≤ M/20 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    apply le_of_mul_le_mul_right _ (show 0 < 2*K+1 by positivity)
    rw [mul_assoc,mul_comm M]
    exact (Nat.div_mul_le_self z W).trans (le_of_not_ge ht)
  have h₃ : J*M+h+A ≤ (J+K+1)*M := by rw [Nat.succ_mul,add_mul];omega
  apply (finite hC hp hδ hh (hJ M A d · ha hd) hl hr h₃ hn h₂ hT he hd).trans
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by positivity)
  have h₄ : (z:ℝ) ≤ 2*W*h := by exact_mod_cast hu
  change -(c)*(h:ℝ) ≤ -(c/(2*W))*z
  field_simp
  linarith only [h₄]

end Bounds.Wide
