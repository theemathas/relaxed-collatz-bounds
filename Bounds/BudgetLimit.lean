import Bounds.PriceLimit
import Bounds.BudgetDual

/-! Exact speed with a hard cap on exceptions. The endpoints have
different meanings: at zero we obtain the one-sided limit only. -/

noncomputable section
namespace Bounds.Budget
open Density Real Filter
open scoped Topology

/-- The speed per natural logarithm when at most ρ log x exceptions
are allowed. At zero this denotes the limit through positive rates. -/
def curve (ρ : ℝ) : ℝ := ⨆ r : {r : ℝ // 0 ≤ r}, Price.speed r - r.val*ρ

variable {ρ σ r C ε : ℝ}

private theorem bound (hr : 0 ≤ ρ) (r : {r : ℝ // 0 ≤ r}) :
    Price.speed r - r.val*ρ ≤ response (1/2) :=
  (sub_le_self _ (mul_nonneg r.property hr)).trans (Price.speed_spec r.property).2.1

theorem price_le (hr : 0 ≤ ρ) (h : 0 ≤ r) :
    Price.speed r - r*ρ ≤ curve ρ :=
  le_ciSup (f:=fun u : {r : ℝ // 0 ≤ r} => Price.speed u - u.val*ρ)
    ⟨response (1/2),by rintro _ ⟨z,rfl⟩; exact bound hr z⟩ ⟨r,h⟩

theorem curve_le (h : ∀ r : ℝ, 0 ≤ r → Price.speed r - r*ρ ≤ C) : curve ρ ≤ C := by
  letI : Nonempty {r : ℝ // 0 ≤ r} := ⟨⟨0,le_rfl⟩⟩
  exact ciSup_le fun r => h r r.property

theorem base (hr : 0 ≤ ρ) : Density.speed ≤ curve ρ := by
  simpa [Price.speed_free] using price_le hr (le_refl (0:ℝ))

theorem curve_pos (hr : 0 ≤ ρ) : 0 < curve ρ := Density.speed_pos.trans_le (base hr)

theorem curve_anti (hr : 0 ≤ ρ) (h : ρ ≤ σ) : curve σ ≤ curve ρ :=
  curve_le fun _ hk =>
    (sub_le_sub_left (mul_le_mul_of_nonneg_left h hk) _).trans (price_le hr hk)

theorem curve_convex {u v : ℝ} (hr : 0 ≤ ρ) (hs : 0 ≤ σ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : u+v=1) : curve (u*ρ+v*σ) ≤ u*curve ρ+v*curve σ := by
  apply curve_le
  intro r h
  linarith only [mul_le_mul_of_nonneg_left (price_le hr h) hu,
    mul_le_mul_of_nonneg_left (price_le hs h) hv,congrArg (· * Price.speed r) he]

theorem curve_zero : curve 0 = 3/log (4/3) := by
  apply le_antisymm
  · rw [← Price.response_half]
    exact curve_le fun r h => bound le_rfl ⟨r,h⟩
  apply le_of_tendsto Price.speed_limit
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r h
  simpa using price_le (le_refl (0:ℝ)) h

theorem limit_zero : Tendsto curve (𝓝[>] 0) (𝓝 (3/log (4/3))) := by
  rw [← curve_zero]
  apply tendsto_order.2
  constructor
  · intro C hC
    obtain ⟨r,hr⟩ := exists_lt_of_lt_ciSup hC
    have h : ContinuousWithinAt (fun x : ℝ => Price.speed r - r.val*x) (Set.Ioi 0) 0 :=
      (show Continuous (fun x : ℝ => Price.speed r - r.val*x) by fun_prop).continuousWithinAt
    filter_upwards [h.eventually (lt_mem_nhds hr),self_mem_nhdsWithin] with ρ hρ h₀
    exact hρ.trans_le (price_le (le_of_lt (Set.mem_Ioi.mp h₀)) r.property)
  intro C hC
  filter_upwards [self_mem_nhdsWithin] with ρ h
  exact (curve_anti le_rfl (Set.mem_Ioi.mp h).le).trans_lt hC

theorem curve_below (hr : 0 < ρ) : curve ρ < 3/log (4/3) := by
  rw [← Price.response_half]
  let R := response (1/2)/ρ
  have h₀ : 0 < response (1/2) := (Price.speed_pos (r:=0) le_rfl).trans (Price.below le_rfl)
  have hR : 0 < R := div_pos h₀ hr
  apply lt_of_le_of_lt _ (Price.below hR.le)
  apply curve_le
  intro r h
  rcases le_total r R with hh|hh
  · exact (sub_le_self _ (mul_nonneg h hr.le)).trans (Price.speed_mono h hh)
  have hh' := (div_le_iff₀ hr).mp hh
  exact (sub_nonpos.mpr ((Price.below h).le.trans hh')).trans (Price.speed_pos hR.le).le

theorem lower_of_curve (_hr : 0 ≤ ρ) (hc : C < curve ρ) : Rare 1 (Fits C ρ) := by
  obtain ⟨r,h⟩ := exists_lt_of_lt_ciSup hc
  have he : C+r.val*ρ < Price.speed r := lt_sub_iff_add_lt.mp h
  apply (Price.lower_closed r.property he).mono
  rintro x ⟨a,b,e,p,ha,hb⟩
  exact ⟨a,b,e,p,by linarith only [ha,mul_le_mul_of_nonneg_left hb r.property]⟩

theorem upper_of_curve (hr : 0 < ρ) (hc : curve ρ < C) :
    Rare 2 (fun x => ¬ Fits C ρ x) := by
  have hp := (curve_pos hr.le).trans hc
  apply upper hp hr
  apply feasible hp hr
  intro r h
  exact sub_lt_iff_lt_add.mp ((price_le hr.le h).trans_lt hc)

theorem speed_tails (hr : 0 < ρ) (he : 0 < ε) :
    Rare 1 (Fits (curve ρ-ε) ρ) ∧ Rare 2 (fun x => ¬ Fits (curve ρ+ε) ρ x) :=
  ⟨lower_of_curve hr.le (by linarith),upper_of_curve hr (by linarith)⟩

theorem typical (hr : 0 < ρ) (he : 0 < ε) :
    ZeroDensity (fun x => Fits (curve ρ-ε) ρ x ∨ ¬ Fits (curve ρ+ε) ρ x) := by
  obtain ⟨h₁,h₂⟩ := speed_tails hr he
  exact ((h₁.relax (by decide : 0 < 2)).or h₂ (by decide)).zero (by decide)

end Bounds.Budget
