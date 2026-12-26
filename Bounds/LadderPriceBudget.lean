import Bounds.LadderPriceMesh

/-!
# Rational intervals for the hard-budget curve

For budget zero the curve is the one-sided limit through positive
rates. This checker makes no pointwise assertion at zero exceptions.
-/

namespace Bounds.Price.Certificate
open Real Filter Budget
open scoped Topology

variable {ρ ε a b : ℚ}

inductive CapUpper where
  | mesh (w : Mesh)
  | ordinary (j : ℕ)

def capCheck (ρ b : ℚ) : CapUpper → Bool
  | .mesh w => meshTest ρ b w
  | .ordinary j => decide (0 < b ∧ 3 < b*short (1/7) j)

theorem cap_sound {w : CapUpper} (hρ : 0 ≤ (ρ:ℝ)) (h : capCheck ρ b w = true) :
    curve ρ ≤ (b:ℝ) := by
  cases w with
  | mesh u => exact mesh_sound hρ h
  | ordinary j =>
    simp only [capCheck,decide_eq_true_eq] at h
    have hb : 0 < (b:ℝ) := by exact_mod_cast h.1
    have h₀ : 3 < (b:ℝ)*short (1/7) j := by exact_mod_cast h.2
    have h₁ : (short (1/7) j:ℝ) ≤ log (4/3) := by simpa using fourThirds.left j
    apply (curve_anti le_rfl hρ).trans
    rw [curve_zero,div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<4/3))]
    exact h₀.le.trans (mul_le_mul_of_nonneg_left h₁ hb.le)

theorem cap_complete (hρ : 0 ≤ (ρ:ℝ)) (hb : curve ρ < (b:ℝ)) :
    ∃ w : CapUpper, capCheck ρ b w = true := by
  rcases hρ.eq_or_lt with hz | hp
  · have hp := (curve_pos hρ).trans hb
    rw [←hz,curve_zero,div_lt_iff₀ (log_pos (by norm_num : (1:ℝ)<4/3))] at hb
    have ht : Tendsto (fun n => (short (1/7) n:ℝ)) atTop (𝓝 (log (4/3))) := by
      simpa using fourThirds.limLeft
    obtain ⟨j,hj⟩ := ((ht.const_mul (b:ℝ)).eventually (lt_mem_nhds hb)).exists
    have h₀ : 3 < (b:ℝ)*short (1/7) j := hj
    exact ⟨.ordinary j,decide_eq_true ⟨by exact_mod_cast hp,by exact_mod_cast h₀⟩⟩
  obtain ⟨w,hw⟩ := mesh_complete hp hb
  exact ⟨.mesh w,hw⟩

def budget (ρ ε a b : ℚ) (u : Support) (v : CapUpper) : Bool :=
  supportTest ρ a u && capCheck ρ b v && decide (b-a < ε)

theorem budget_sound {u : Support} {v : CapUpper} (hρ : 0 ≤ (ρ:ℝ))
    (h : budget ρ ε a b u v = true) :
    (a:ℝ) < curve ρ ∧ curve ρ ≤ b ∧ b-a < ε := by
  simp only [budget,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨support_sound hρ h.1.1,cap_sound hρ h.1.2,h.2⟩

theorem budget_complete (hρ : 0 ≤ (ρ:ℝ)) (he : 0 < ε) :
    ∃ (a b : ℚ) (u : Support) (v : CapUpper), budget ρ ε a b u v = true := by
  obtain ⟨a,b,h₀,h₁,h₂,h₃⟩ := rationals (curve_pos hρ) he
  obtain ⟨u,hu⟩ := support_complete hρ h₀ h₁
  obtain ⟨v,hv⟩ := cap_complete hρ h₂
  exact ⟨a,b,u,v,by simp [budget,hu,hv,h₃]⟩

#print axioms budget_sound
#print axioms budget_complete

end Bounds.Price.Certificate
