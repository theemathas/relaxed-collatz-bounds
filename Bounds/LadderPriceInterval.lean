import Bounds.LadderPriceEnds

/-!
# Arbitrarily accurate speed intervals

The lower and upper price tests may be refined independently.
-/

namespace Bounds.Price.Certificate
open Real Filter
open scoped Topology

variable {r C ε : ℚ}

private theorem compare {f g : ℕ → ℝ} {x y : ℝ}
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) (h : x < y) :
    ∃ j, f j < g j := by
  obtain ⟨z,hx,hy⟩ := exists_between h
  obtain ⟨j,h₁,h₂⟩ := ((hf.eventually (gt_mem_nhds hx)).and
    (hg.eventually (lt_mem_nhds hy))).exists
  exact ⟨j,lt_trans (show f j < z from h₁) (show z < g j from h₂)⟩

theorem before_complete (hr : 0 ≤ (r:ℝ)) (hC : 0 < (C:ℝ))
    (h : (C:ℝ) < speed r) : ∃ w : Lower, before r C w = true := by
  rw [lt_speed hr hC,div_lt_iff₀ (factor_pos hC.le)] at h
  have hu : Tendsto (fun n => (long (1/2) n:ℝ)) atTop (𝓝 (log 3)) := by
    simpa using three.limRight
  have hv : Tendsto (fun n => (short (1/2) n:ℝ)) atTop (𝓝 (log 3)) := by
    simpa using three.limLeft
  have hw : Tendsto (fun n => (long (1/3) n:ℝ)) atTop (𝓝 (log 2)) := by
    simpa using two.limRight
  have hm := effective_limit hr hC.le long_pos hu
  obtain ⟨j,hj⟩ := compare ((hw.const_mul (C:ℝ)).sub_const 1)
    (hm.mul ((hv.const_mul (C:ℝ)).const_add 1)) h
  let t := effective r C (long (1/2) j)
  have hz := three.pos j
  have hd : 0 < 1+(C:ℝ)*short (1/2) j := by positivity
  have h₀ : ((C:ℝ)*long (1/3) j-1)/(1+(C:ℝ)*short (1/2) j) < μ t :=
    (div_lt_iff₀ hd).mpr hj
  obtain ⟨c,B,D,H,hh⟩ := exists_left (nonneg hr hC.le (long_pos j)) h₀
  refine ⟨⟨c,B,H,D,j⟩,decide_eq_true ?_⟩
  exact ⟨by exact_mod_cast hC,by exact_mod_cast (div_lt_iff₀ hd).mp hh⟩

theorem after_complete (hr : 0 ≤ (r:ℝ)) (h : speed r < (C:ℝ)) :
    ∃ w : Upper, after r C w = true := by
  have hC := (speed_pos hr).trans h
  rw [speed_lt hr hC,lt_div_iff₀ (factor_pos hC.le)] at h
  have hu : Tendsto (fun n => (short (1/2) n:ℝ)) atTop (𝓝 (log 3)) := by
    simpa using three.limLeft
  have hv : Tendsto (fun n => (long (1/2) n:ℝ)) atTop (𝓝 (log 3)) := by
    simpa using three.limRight
  have hw : Tendsto (fun n => (short (1/3) n:ℝ)) atTop (𝓝 (log 2)) := by
    simpa using two.limLeft
  have hm := effective_limit hr hC.le three.pos hu
  obtain ⟨j,hj⟩ := compare (hm.mul ((hv.const_mul (C:ℝ)).const_add 1))
    ((hw.const_mul (C:ℝ)).sub_const 1) h
  let t := effective r C (short (1/2) j)
  have hz := long_pos j
  have hd : 0 < 1+(C:ℝ)*long (1/2) j := by positivity
  have h₀ : μ t < ((C:ℝ)*short (1/3) j-1)/(1+(C:ℝ)*long (1/2) j) :=
    (lt_div_iff₀ hd).mpr hj
  obtain ⟨n,hn⟩ := (upper_iff (nonneg hr hC.le (three.pos j))).mp h₀
  refine ⟨⟨n,j⟩,decide_eq_true ?_⟩
  exact ⟨by exact_mod_cast hC,by exact_mod_cast (lt_div_iff₀ hd).mp hn⟩

theorem rationals {x : ℝ} (hx : 0 < x) (he : 0 < ε) : ∃ a b : ℚ,
    0 < (a:ℝ) ∧ (a:ℝ) < x ∧ x < b ∧ b-a < ε := by
  have he' : 0 < (ε:ℝ) := by exact_mod_cast he
  obtain ⟨a,h₁,h₂⟩ := exists_rat_btwn (max_lt hx (by linarith : x-ε/2 < x))
  obtain ⟨b,h₃,h₄⟩ := exists_rat_btwn (show x < x+ε/2 by linarith)
  obtain ⟨h₀,h₁⟩ := max_lt_iff.mp h₁
  exact ⟨a,b,h₀,h₂,h₃,by exact_mod_cast (show (b:ℝ)-a < ε by linarith)⟩

def interval (r ε a b : ℚ) (u : Lower) (v : Upper) : Bool :=
  before r a u && after r b v && decide (b-a < ε)

theorem interval_sound {a b : ℚ} {u : Lower} {v : Upper} (hr : 0 ≤ (r:ℝ))
    (h : interval r ε a b u v = true) :
    (a:ℝ) < speed r ∧ speed r < b ∧ b-a < ε := by
  simp only [interval,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨before_sound hr h.1.1,after_sound hr h.1.2,h.2⟩

theorem interval_complete (hr : 0 ≤ (r:ℝ)) (he : 0 < ε) :
    ∃ (a b : ℚ) (u : Lower) (v : Upper), interval r ε a b u v = true := by
  obtain ⟨a,b,h₀,h₁,h₂,h₃⟩ := rationals (speed_pos hr) he
  obtain ⟨u,hu⟩ := before_complete hr h₀ h₁
  obtain ⟨v,hv⟩ := after_complete hr h₂
  exact ⟨a,b,u,v,by simp [interval,hu,hv,h₃]⟩

#print axioms interval_sound
#print axioms interval_complete

end Bounds.Price.Certificate
