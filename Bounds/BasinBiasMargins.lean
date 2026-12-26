import Bounds.BasinMeanWindow
import Bounds.SpeedCanonical

/-! The same absolute up-count test gives a fast construction and a
lower bound on all competitors through the crossing argument. -/
noncomputable section
namespace Bounds.BasinMean
open RelaxedCollatz Real Density Filter
open scoped Classical

variable {u K B : ℝ} {h x T : ℕ}

structure Margins (K B u : ℝ) : Prop where
  upper : 1+(μ+K/u) ≤ (speed+B/u)*drift (μ+K/u)
  lower : 1/u ≤ 1+(μ-K/u)-(speed-B/u)*drift (μ-K/u)
  positive : 0 ≤ μ-K/u
  slower : 0 ≤ speed-B/u
  capped : speed+B/u ≤ speed+1

theorem margins (hK : 0<K) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ u : ℝ in atTop, Margins K B u := by
  have hs := speed_pos
  have hμ : 0 < μ := by linarith only [SpeedCanonical.lower_mean]
  have h₃ := log_pos (show (1:ℝ)<3 by norm_num)
  have hd := drift_half μ_half
  have he : speed * drift μ = 1+μ := div_mul_cancel₀ _ hd.ne'
  let B := ((1+(speed+1)*log 3)*K+1)/drift μ
  have hb : 0<B := div_pos (by positivity) hd
  have hB : B*drift μ = (1+(speed+1)*log 3)*K+1 := div_mul_cancel₀ _ hd.ne'
  refine ⟨B,hb,?_⟩
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop (K/μ),
    eventually_ge_atTop (B/speed)] with u hu h₁ h₂
  have hp := hb.trans_le hu
  have h₄ : B/u ≤ 1 := (div_le_iff₀ hp).mpr (by simpa)
  have h₅ : 0 ≤ K/u*log 3 := by positivity
  have h₆ : B/u*drift μ = (1+(speed+1)*log 3)*(K/u)+1/u := by
    field_simp
    linarith only [hB]
  refine ⟨?_,?_,sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by
    rw [mul_comm];exact (div_le_iff₀ hμ).mp h₁)),
    sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by rw [mul_comm];exact (div_le_iff₀ hs).mp h₂)),
    by linarith only [h₄]⟩
  · unfold drift at he h₆ ⊢
    linarith only [he,h₆,mul_le_mul_of_nonneg_right h₄ h₅,
      (show (0:ℝ)<1/u by positivity)]
  unfold drift at he h₆ ⊢
  linarith only [he,h₆,h₅,mul_nonneg (div_nonneg hb.le hp.le) h₅]

theorem over_bad (K u : ℝ) (h y : ℕ) (ho : Over (μ+K/u) h y) :
    Bad K u h y := by
  refine ⟨h,le_rfl,by omega,le_trans ?_ (le_abs_self _)⟩
  unfold score
  unfold Over at ho
  linarith only [ho]

theorem cheap_bad (hK : 0<K) (hu : 0<u) {y : ℕ} (hc : Cheap false (μ-K/u) 0 h y) :
    Bad K u h y := by
  obtain ⟨a,b,z,e,q,ha,hb,ht,_⟩ := hc
  refine ⟨b,hb,?_,le_trans ?_ (neg_le_abs _)⟩
  · have hμ : μ-K/u ≤ 1/2 := (sub_le_self _ (by positivity)).trans μ_half
    have h₃ := mul_le_mul_of_nonneg_right hμ (log_nonneg (by norm_num : (1:ℝ)≤3))
    have hd : log 2 ≤ 20*drift (μ-K/u) := by
      unfold drift
      linarith only [h₃,Drift.log_three_upper,log_two_gt_d9]
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ)<2))
    linarith only [ht,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) h)]
  unfold score
  linarith only [ha,Nat.cast_le (α:=ℝ) |>.mpr (best_le q.runs)]

theorem time_upper {L : ℕ} (fin : ∀ x, 2 ≤ x → Within x 1 (L*(Nat.log 2 x)^2))
    (hu : 0<u) (hb : 0<B) (hm : Margins K B u)
    (hh : (speed+1)*log 2 ≤ h)
    (hx : 0<x) (ht : ⌊(speed+1)*log x⌋₊ ≤ T) (hd : T ≤ 2^h)
    (good : ¬ Hit (Bad K u h) T (2^h) x) :
    (tau x:ℝ) ≤ (speed+B/u)*log x + L*(h:ℝ)^2 := by
  have hs := speed_pos
  have hc : 0 < speed+B/u := by positivity
  have hh' := (mul_le_mul_of_nonneg_right hm.capped
    (log_nonneg (by norm_num : (1:ℝ)≤2))).trans hh
  have ht' := (Nat.floor_mono (mul_le_mul_of_nonneg_right hm.capped (log_nat_nonneg x))).trans ht
  have hf (y) (hy : ¬ Bad K u h y) := mean_block hc hm.upper hh' y
    (fun ho => hy (over_bad K u h y ho))
  have hk := (twoPart_of_not_hit hc.le hf (quadratic_finish fin h) hx ht' hd good).cost hx
  push_cast at hk
  exact hk

theorem time_lower (hu : 0<u) (hK : 0<K) (hb : 0<B) (hm : Margins K B u)
    (hh : speed*log 2 ≤ 1/u*h) (hp : 0<h)
    (hx : 0<x) (ht : ⌊(speed+1)*log x⌋₊ ≤ T)
    (good : ¬ Hit (Bad K u h) T (2^h) x) :
    (speed-B/u)*(log x - (h+1:ℝ)*log 2) ≤ (tau x:ℝ) := by
  have h₁ := sub_le_self speed (show 0 ≤ B/u by positivity)
  have h₂ := log_nonneg (by norm_num : (1:ℝ)≤2)
  by_cases htau : tau x ≤ T
  · obtain ⟨a,b,q,he⟩ := steps_runs (tau_attained hx)
    obtain ⟨e,p⟩ := trace_of_runs q
    have hbad : ¬ Hit (Cheap false (μ-K/u) 0 h) T (2^h) x := by
      rintro ⟨a,b,y,e,m,h,h',g⟩
      exact good ⟨a,b,y,e,m,h,h',cheap_bad hK hu g⟩
    have hd := drift_half ((sub_le_self μ (show 0 ≤ K/u by positivity)).trans μ_half)
    have hh' := (mul_le_mul_of_nonneg_right h₁ h₂).trans
      (hh.trans (mul_le_mul_of_nonneg_right hm.lower (Nat.cast_nonneg _)))
    rw [←he,Nat.cast_add]
    exact lower_no_hit hm.slower hm.positive hd hp hh' hx hbad p (by simp) (he.le.trans htau)
  have hl : (speed+1)*log x < tau x := Nat.lt_of_floor_lt (by omega)
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hm.slower).trans
    ((mul_le_mul_of_nonneg_right (show speed-B/u ≤ speed+1 by linarith) (log_nat_nonneg x)).trans hl.le)

#print axioms time_upper
#print axioms time_lower
end Bounds.BasinMean
