import Bounds.BudgetLimit
import Bounds.LadderSingleSpeed

/-! A finite collection of prices suffices for uniform lower bounds
over the entire curve of exception allowances. -/

noncomputable section
namespace Bounds.Price
open Real Finset Filter
open scoped Classical Topology

variable {r s ε : ℝ}

theorem speed_lip (hr : 0 ≤ r) (h : r ≤ s) :
    speed s - speed r ≤ 8*(s-r) := by
  have hs := hr.trans h
  have h₁ := (speed_pos hr).le
  have h₂ := (speed_pos hs).le
  have h₃ := quote_anti hs h₁ (speed_mono hr h)
  have hc := factor_pos h₁
  have h' : quote s (speed r) - (s-r)/(1+speed r*log 3) ≤ quote r (speed r) := by
    unfold quote
    rw [← abs_of_nonneg (div_nonneg (sub_nonneg.mpr h) hc.le),sub_div]
    exact μ_price _ (price_nonneg hs h₁) _ (price_nonneg hr h₁)
  rw [(speed_spec hs).2.2] at h₃
  rw [(speed_spec hr).2.2] at h'
  have hg : target (speed s) ≤ target (speed r) + (s-r)/(1+speed r*log 3) :=
    by linarith only [h',h₃]
  rw [target,target,← add_div,div_le_div_iff₀ (factor_pos h₂) hc] at hg
  have hb : 1+speed s*log 3 ≤ 13 := (Single.factor_bounds hs).2
  have hm := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h)
  have hl : 13 ≤ 8*(log 2+log 3) :=
    by linarith only [log_two_gt_d9,Density.log_three_lower]
  apply le_of_mul_le_mul_right _ (by linarith only [hl] : 0 < log 2+log 3)
  linarith only [hg,hm,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)]

theorem net (he : 0 < ε) :
    ∃ S : Finset ℝ, (∀ r ∈ S, 0 ≤ r) ∧
      ∀ s : ℝ, 0 ≤ s → ∃ r ∈ S, r ≤ s ∧ speed s ≤ speed r+ε := by
  let d := ε/8
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨R,hR,h⟩ := ((eventually_ge_atTop 0).and
    (speed_limit.eventually (lt_mem_nhds (sub_lt_self _ he)))).exists
  let K := ⌊R/d⌋₊
  refine ⟨insert R ((range (K+1)).image (fun j : ℕ => (j:ℝ)*d)),?_,?_⟩
  · intro r hr
    rcases mem_insert.mp hr with rfl|h'
    · exact hR
    obtain ⟨j,_,rfl⟩ := mem_image.mp h'
    positivity
  intro s hs
  by_cases hr : R ≤ s
  · refine ⟨R,mem_insert_self ..,hr,?_⟩
    have hb := (speed_spec hs).2.1
    rw [response_half] at hb
    linarith only [h,hb]
  let j := ⌊s/d⌋₊
  have h₁ : j ≤ K := Nat.floor_mono (div_le_div_of_nonneg_right (le_of_not_ge hr) hd.le)
  have h₂ : j*d ≤ s := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have h₃ : s < ((j:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  refine ⟨j*d,mem_insert_of_mem (mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le h₁),rfl⟩),
    h₂,?_⟩
  have h₄ : 8*d = ε := by unfold d; ring
  linarith only [speed_lip (by positivity) h₂,h₃,h₄]

def violation (b ε : ℝ) (x : ℕ) : Prop :=
  ∃ a m e : ℕ, Density.Trace x a m 1 e ∧
    (a:ℝ)+m < (Budget.curve ((e:ℝ)/log x)+b-ε)*log x

theorem finite_test (b : ℝ) (he : 0 < ε) :
    ∃ S : Finset ℝ, (∀ r ∈ S, 0 ≤ r) ∧ ∀ x, violation b (2*ε) x →
      ∃ r ∈ S, Fast r (speed r+b-ε) x := by
  obtain ⟨S,hS,h⟩ := net he
  refine ⟨S,hS,?_⟩
  rintro x ⟨a,m,e,t,hc⟩
  have hl : 0 < log x := lt_of_le_of_ne (log_natCast_nonneg _) (by
    intro hh; rw [← hh,mul_zero] at hc; exact hc.not_ge (by positivity))
  have h₁ : (a+m:ℝ)/log x-b+2*ε < Budget.curve ((e:ℝ)/log x) := by
    linarith only [(div_lt_iff₀ hl).mpr hc]
  obtain ⟨⟨s,hs⟩,hu⟩ := exists_lt_of_lt_ciSup h₁
  change _ < speed s-s*((e:ℝ)/log x) at hu
  obtain ⟨r,hr,hrs,hv⟩ := h s hs
  refine ⟨r,hr,_,_,_,t,?_⟩
  have hw := mul_lt_mul_of_pos_right hu hl
  rw [add_mul,sub_mul,sub_mul,div_mul_cancel₀ _ hl.ne',mul_assoc s,
    div_mul_cancel₀ _ hl.ne'] at hw
  linarith only [hw,mul_le_mul_of_nonneg_right hv hl.le,
    mul_le_mul_of_nonneg_right hrs (Nat.cast_nonneg e)]

end Bounds.Price
