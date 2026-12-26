import Bounds.ProgressionRare
import Bounds.ProgressionForced
import Bounds.PriceTilt
import Bounds.PriceSpeed
import Bounds.SpeedCanonical

/-! Choose a priced dyadic test below the speed and control the
rounding of the binary suffix and the local observation length. -/

noncomputable section
namespace Bounds.Progression
open Density Real Filter

def width (θ : ℝ) (M : ℕ) := ⌈θ/(1-θ)*M⌉₊

variable {θ D C r p t η : ℝ} {M L B y : ℕ}

theorem setting_exists (hr : 0 ≤ r) (h : C < Price.speed r+θ*extra) :
    ∃ D t p, Setting D r t p ∧ Price.Tail t p ∧ C < D+θ*extra := by
  have h₁ : 2 < Price.speed r := by
    have hm := Price.speed_mono (r:=0) le_rfl hr
    rw [Price.speed_free] at hm
    linarith only [hm,SpeedCanonical.lower_speed]
  obtain ⟨D,hD,hD'⟩ := exists_between (max_lt h₁ (show C-θ*extra < Price.speed r by linarith))
  have ⟨hd,h₂⟩ := max_lt_iff.mp hD
  have h₃ : 0 < D := by linarith only [hd]
  have hs := (Price.lt_speed hr h₃).mp hD'
  obtain ⟨p,hp,hp'⟩ := exists_between hs
  have h₄ : 1 < D*log 2 := by
    linarith only [log_two_gt_d9,mul_lt_mul_of_pos_right hd
      (log_pos (by norm_num : (1:ℝ)<2))]
  have hd' := Price.factor_pos h₃.le
  have hp₀ := (div_pos (sub_pos.mpr h₄) hd').trans hp
  have h₅ := (div_lt_iff₀ hd').mp hp
  have ht := Price.price_nonneg hr h₃.le
  refine ⟨D,_,p,⟨h₃,hr,ht,mul_div_cancel₀ _ hd'.ne',by linarith only [h₅],
    hp₀.le,drift_half (hp'.le.trans (Price.μ_half _ ht))⟩,
    Price.under_bound ht hp₀ hp',by linarith only [h₂]⟩

theorem width_lower (_ht : 0 < θ) (ht' : θ < 1) (M : ℕ) :
    θ*((width θ M:ℝ)+M) ≤ width θ M := by
  have h : θ/(1-θ)*M ≤ width θ M := Nat.le_ceil _
  rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr ht')] at h
  linarith only [h]

theorem start_bounds (hB : 2 ≤ B) (hy : y < 2^M) :
    2 ≤ start B y ∧ log (start B y) ≤ ((B:ℝ)+M)*log 2 := by
  have hh : 2^2 ≤ 2^B*(y+1) := (Nat.pow_le_pow_right (by decide) hB).trans
    (Nat.le_mul_of_pos_right _ (by omega))
  have hp : 2 ≤ start B y := by unfold start; omega
  refine ⟨hp,?_⟩
  have h₂ : (start B y:ℝ) ≤ 2^B*2^M := by exact_mod_cast start_le B hy
  have he := log_le_log (Nat.cast_pos.mpr (by omega : 0 < start B y)) h₂
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at he
  linarith only [he]

theorem eventually_width (ht : 0 < θ) (ht' : θ < 1) (hc : 0 < C) :
    ∃ K : ℕ, ∀ᶠ M : ℕ in atTop,
      2 ≤ width θ M ∧ C*((width θ M:ℝ)+M)*log 2 ≤ (K:ℝ)*M := by
  let a := θ/(1-θ)
  have ha : 0 < a := div_pos ht (sub_pos.mpr ht')
  obtain ⟨K,hK⟩ := exists_nat_gt (C*(a+2)*log 2)
  refine ⟨K,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop ha).eventually
    (eventually_ge_atTop 2),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1:ℝ))] with M hm hm'
  have hl : (2:ℝ) ≤ width θ M := hm.trans (Nat.le_ceil _)
  have hu : (width θ M:ℝ) < a*M+1 := Nat.ceil_lt_add_one (by positivity)
  have hh : (width θ M:ℝ)+M ≤ (a+2)*M := by linarith only [hu,hm']
  refine ⟨by exact_mod_cast hl,?_⟩
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hc.le)
    (log_pos (by norm_num : (1:ℝ)<2)).le
  linarith only [h,mul_le_mul_of_nonneg_right hK.le (Nat.cast_nonneg M)]

theorem Setting.horizon (s : Setting D r t p) (hη : 0 < η) :
    ∃ L : ℕ, 20 ≤ L ∧ ∀ᶠ M : ℕ in atTop,
      0 < M/L ∧ D*log 2 ≤ (1+p-D*drift p)*↑(M/L:ℕ) ∧
      D*((↑(M/L:ℕ):ℝ)+3) ≤ η*M := by
  have hd : 0 < 1+p-D*drift p := by unfold drift; linarith only [s.step]
  obtain ⟨L,hL⟩ := exists_nat_gt (max 20 (4*D/η))
  have ⟨h₁,h₂⟩ := max_lt_iff.mp hL
  have hl : 20 < L := by exact_mod_cast h₁
  have hg := grow (by omega : 0 < L)
  have h₃ := (div_lt_iff₀ hη).mp h₂
  refine ⟨L,hl.le,?_⟩
  filter_upwards [hg.eventually (eventually_gt_atTop 0),
    hg.eventually ((tendsto_natCast_atTop_atTop.const_mul_atTop hd).eventually
      (eventually_ge_atTop (D*log 2)))] with M hm h
  refine ⟨hm,h,?_⟩
  have h₄ : (1:ℝ) ≤ ↑(M/L:ℕ) := by exact_mod_cast hm
  have h₅ : (L:ℝ)*↑(M/L:ℕ) ≤ M := by exact_mod_cast Nat.mul_div_le M L
  linarith only [mul_le_mul_of_nonneg_left h₄ s.rate.le,
    mul_le_mul_of_nonneg_left h₅ hη.le,
    mul_le_mul_of_nonneg_right h₃.le (Nat.cast_nonneg (M/L))]

end Bounds.Progression
