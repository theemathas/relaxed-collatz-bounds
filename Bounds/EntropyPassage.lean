import Bounds.LadderClock

/-! Simultaneous first passage for all real targets above one fixed barrier.
There is no sum over targets in the exceptional count. -/
noncomputable section
namespace Bounds.Limits
open Real Density Variable
open scoped Classical

variable {C : ℝ} {x z : ℕ}

/-- The first time at or below each target lies in the indicated two-sided window. -/
def Passage (C : ℝ) (z x : ℕ) : Prop :=
  ∀ y : ℝ, (2:ℝ)^z ≤ y → y ≤ x →
    ∃ t : ℕ, (Prefix.ordinary^[t] x : ℝ) ≤ y ∧
      (∀ k < t, y < (Prefix.ordinary^[k] x : ℝ)) ∧
      |(t:ℝ) - rate*log (x/y)| ≤ C*√(z*log x)

private theorem half (x : ℕ) : x ≤ 2*Prefix.ordinary x := by
  unfold Prefix.ordinary
  split <;> omega

theorem passage_of_accurate (hz : 1 ≤ z) (h : Clock.Accurate C z x) :
    Passage (C+rate) z x := by
  intro y hy hyx
  obtain ⟨T,hT,hh⟩ := h
  have he : ∃ t : ℕ, (Prefix.ordinary^[t] x : ℝ) ≤ y :=
    ⟨T,le_trans (by exact_mod_cast hT) hy⟩
  let t := Nat.find he
  have ht : t ≤ T := Nat.find_min' he (le_trans (by exact_mod_cast hT) hy)
  have hu : (Prefix.ordinary^[t] x : ℝ) ≤ y := Nat.find_spec he
  have hm : ∀ k < t, y < (Prefix.ordinary^[k] x : ℝ) :=
    fun _ hk => lt_of_not_ge (Nat.find_min he hk)
  have h₂ : (2:ℝ) ≤ y := (le_self_pow₀ (by norm_num) (by omega : z ≠ 0)).trans hy
  have hyp : 0 < y := by linarith only [h₂]
  have hxp := hyp.trans_le hyx
  have hl : y ≤ 2*(Prefix.ordinary^[t] x : ℝ) := by
    cases ht' : t with
    | zero =>
      rw [Function.iterate_zero_apply]
      linarith only [hyx,hxp]
    | succ k =>
      rw [Function.iterate_succ_apply']
      exact (hm k (by omega)).le.trans (by exact_mod_cast half _)
  have hv : 0 < (Prefix.ordinary^[t] x : ℝ) := by linarith only [hyp,hl]
  have h₃ := log_le_log hyp hl
  rw [log_mul (by norm_num) hv.ne'] at h₃
  have h₄ := log_le_log hv hu
  have h₅ : log 2 ≤ √(z*log x) := by
    have hz' : (1:ℝ) ≤ z := by exact_mod_cast hz
    apply le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul (Clock.log2_bounds.2.trans hz')
      (log_le_log (by norm_num) (h₂.trans hyx)) (by positivity) (by positivity)
  refine ⟨t,hu,hm,?_⟩
  rw [log_div hxp.ne' hyp.ne']
  obtain ⟨ha,hb⟩ := abs_le.mp (hh t ht)
  apply abs_le.mpr
  constructor
  · linarith only [ha,mul_le_mul_of_nonneg_left h₄ rate_pos.le,
      mul_nonneg rate_pos.le (sqrt_nonneg (z*log x))]
  linarith only [hb,mul_le_mul_of_nonneg_left h₃ rate_pos.le,
    mul_le_mul_of_nonneg_left h₅ rate_pos.le]

/-- Uniform in the upper endpoint, with ordinary time counted in single operations. -/
theorem passage : ∃ C a K : ℝ, 0<C ∧ 0<a ∧ 0<K ∧ ∀ z N : ℕ, 1≤z →
    mass N (fun x => ¬Passage C z x) ≤ (N:ℝ)*K*exp (-a*z) := by
  obtain ⟨D,a,K,hD,ha,hK,h⟩ := Clock.uniform
  exact ⟨D+rate,a,K,add_pos hD rate_pos,ha,hK,fun z N hz =>
    le_trans (mass_mono le_rfl (fun _ _ hp => mt (passage_of_accurate hz) hp)) (h z N hz)⟩

#print axioms passage
end Bounds.Limits
