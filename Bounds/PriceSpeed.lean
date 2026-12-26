import Bounds.PriceMean
import Bounds.DensityUpper

/-! The unique boundary for length plus a price per even-input up.
Both the dyadic cost and the required up rate depend on the
candidate coefficient in front of the natural logarithm. -/

noncomputable section
namespace Bounds.Price
open Density Real

def target (C : ℝ) := (C*log 2-1)/(1+C*log 3)
def quote (r C : ℝ) := μ (r/(1+C*log 3))

variable {r s C D : ℝ}

theorem factor_pos (hc : 0 ≤ C) : 0 < 1+C*log 3 := by
  have := log_pos (by norm_num : (1:ℝ)<3)
  positivity

theorem price_nonneg (hr : 0 ≤ r) (hc : 0 ≤ C) : 0 ≤ r/(1+C*log 3) :=
  div_nonneg hr (factor_pos hc).le

theorem target_increasing (hc : 0 ≤ C) (h : C < D) : target C < target D := by
  rw [target,target,div_lt_div_iff₀ (factor_pos hc) (factor_pos (hc.trans h.le))]
  linarith only [mul_lt_mul_of_pos_right h
    (add_pos (log_pos (by norm_num : (1:ℝ)<2)) (log_pos (by norm_num : (1:ℝ)<3)))]

theorem quote_anti (hr : 0 ≤ r) (hc : 0 ≤ C) (h : C ≤ D) : quote r D ≤ quote r C := by
  apply μ_mono _ (price_nonneg hr (hc.trans h))
  exact div_le_div_of_nonneg_left hr (factor_pos hc)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (log_pos (by norm_num : (1:ℝ)<3)).le))

theorem μ_cont : ContinuousOn μ (Set.Ici 0) := by
  refine (LipschitzOnWith.of_dist_le_mul (K:=1) ?_).continuousOn
  intro t ht u hu
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using μ_lip t ht u hu

theorem target_response {p : ℝ} (hp : 0 ≤ p) (hh : p ≤ 1/2) :
    target (response p) = p := by
  have h := drift_half hh
  have hr : 0 ≤ response p := (div_pos (by positivity) h).le
  have he : response p * drift p = 1+p := div_mul_cancel₀ _ h.ne'
  rw [target,div_eq_iff (factor_pos hr).ne']
  unfold drift at he
  linarith

theorem boundary (hr : 0 ≤ r) :
    ∃ C, 0 < C ∧ C ≤ response (1/2) ∧ quote r C = target C := by
  let b := response (1/2)
  have hb : 0 < b := div_pos (by norm_num) (drift_half le_rfl)
  let f := fun C => quote r C - target C
  have hden : ContinuousOn (fun C : ℝ => 1+C*log 3) (Set.Icc 0 b) := by fun_prop
  have hn : ∀ C ∈ Set.Icc (0:ℝ) b, 1+C*log 3 ≠ 0 := fun _ h => (factor_pos h.1).ne'
  have hq : ContinuousOn (quote r) (Set.Icc 0 b) :=
    μ_cont.comp (continuousOn_const.div hden hn) (fun C h => price_nonneg hr h.1)
  have ht : ContinuousOn target (Set.Icc 0 b) :=
    (show ContinuousOn (fun C : ℝ => C*log 2-1) (Set.Icc 0 b) by fun_prop).div hden hn
  have ha : 0 < f 0 := by
    simp only [f,quote,target,zero_mul,add_zero,div_one,zero_sub,sub_neg_eq_add]
    linarith [μ_nonneg r hr]
  have hc : f b ≤ 0 := by
    rw [show f b = quote r b - target b from rfl,sub_nonpos]
    unfold b
    rw [target_response (by norm_num) le_rfl]
    exact μ_half _ (price_nonneg hr hb.le)
  obtain ⟨C,hC,he⟩ := intermediate_value_Icc' hb.le (show ContinuousOn f (Set.Icc 0 b) from
    hq.sub ht) (show (0:ℝ) ∈ Set.Icc (f b) (f 0) from ⟨hc,ha.le⟩)
  exact ⟨C,lt_of_le_of_ne hC.1 (fun h => ha.ne (h.symm ▸ he.symm)),hC.2,sub_eq_zero.mp he⟩

def speed (r : ℝ) := Classical.choose (boundary (le_max_right r 0 : 0 ≤ max r 0))

theorem speed_spec (hr : 0 ≤ r) :
    0 < speed r ∧ speed r ≤ response (1/2) ∧ quote r (speed r) = target (speed r) := by
  have h := Classical.choose_spec (boundary (le_max_right r 0))
  change 0 < speed r ∧ speed r ≤ response (1/2) ∧ quote (max r 0) (speed r) = target (speed r) at h
  rwa [max_eq_left hr] at h

theorem speed_pos (hr : 0 ≤ r) : 0 < speed r := (speed_spec hr).1

theorem speed_lt (hr : 0 ≤ r) (hc : 0 < C) :
    speed r < C ↔ μ (r/(1+C*log 3)) < (C*log 2-1)/(1+C*log 3) := by
  obtain ⟨h,_,he⟩ := speed_spec hr
  change speed r < C ↔ quote r C < target C
  constructor
  · intro hh
    exact lt_of_le_of_lt (quote_anti hr h.le hh.le) (he.trans_lt (target_increasing h.le hh))
  intro hh
  by_contra! hk
  rcases hk.eq_or_lt with hk|hk
  · subst C; exact hh.ne he
  exact hh.not_ge ((target_increasing hc.le hk).le.trans (he.symm.trans_le (quote_anti hr hc.le hk.le)))

theorem lt_speed (hr : 0 ≤ r) (hc : 0 < C) :
    C < speed r ↔ (C*log 2-1)/(1+C*log 3) < μ (r/(1+C*log 3)) := by
  obtain ⟨h,_,he⟩ := speed_spec hr
  change C < speed r ↔ target C < quote r C
  constructor
  · intro hh
    exact lt_of_lt_of_le (target_increasing hc.le hh) (he.symm.trans_le (quote_anti hr hc.le hh.le))
  intro hh
  by_contra! hk
  rcases hk.eq_or_lt with hk|hk
  · subst C; exact hh.ne he.symm
  exact hh.not_ge ((speed_lt hr hc).mp hk).le

theorem speed_free : speed 0 = Density.speed := by
  have h := (speed_spec (r:=0) le_rfl).2.2
  rw [quote,zero_div,μ_free] at h
  have he : target (speed 0) = target Density.speed :=
    h.symm.trans (target_response Density.μ_nonneg Density.μ_half).symm
  rcases lt_trichotomy (speed 0) Density.speed with hl|heq|hg
  · exact False.elim ((target_increasing (speed_pos le_rfl).le hl).ne he)
  · exact heq
  exact False.elim ((target_increasing Density.speed_pos.le hg).ne he.symm)

theorem speed_mono (hr : 0 ≤ r) (h : r ≤ s) : speed r ≤ speed s := by
  by_contra! hc
  have he : target (speed s) < quote r (speed s) :=
    (lt_speed hr (speed_pos (hr.trans h))).mp hc
  have hh : quote r (speed s) ≤ quote s (speed s) :=
    μ_mono _ (price_nonneg hr (speed_pos (hr.trans h)).le) _
      (div_le_div_of_nonneg_right h (factor_pos (speed_pos (hr.trans h)).le).le)
  exact he.not_ge (hh.trans_eq (speed_spec (hr.trans h)).2.2)

end Bounds.Price
