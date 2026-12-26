import Bounds.LadderPriceLowerCut

/-!
# From weighted crossing bounds to a power-saving exceptional set
-/

noncomputable section
namespace Bounds.Price
open Density Real Filter
open scoped Classical

variable {r t p L C ν : ℝ} {x h N : ℕ}

theorem fast_hit
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hL : 0 < L) (hl : L < C)
    (hrel : (1+L*log 3)*t = r)
    (hp : C*log 2 ≤ 1+p*(1+L*log 3))
    (hp₀ : 0 ≤ p) (hd : 0 < drift p)
    (hh : 0 < h) (htime : C*log 2 ≤ (1+p-C*drift p)*h)
    (hv : 0 < ν) (hv' : 4*C*ν*log 2 ≤ C-L)
    (hh2 : (h:ℝ)+1 ≤ 2*ν*log N)
    (hx : x < N) (hlog : log N ≤ 2*log x) (q : Fast r L x) :
    Hit (Cut t p h) ⌊L*log N⌋₊ (2^h) x := by
  obtain ⟨a,b,e,w,hcost⟩ := q
  have hx' : 0 < x := by
    by_contra! h
    rw [show x = 0 by omega,Nat.cast_zero,log_zero,mul_zero] at hcost
    exact hcost.not_ge (by positivity)
  have h1 := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr hx') (Nat.cast_le.mpr hx.le)
  have hT : a+b ≤ ⌊L*log N⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_add]
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ r*e)).trans
      (hcost.le.trans (mul_le_mul_of_nonneg_left h1 hL.le))
  have hc0 := hL.trans hl
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have h3 : (h:ℝ)+1 ≤ 4*ν*log x := by
    linarith only [hh2,mul_le_mul_of_nonneg_left hlog hv.le]
  have h4 : L*log x ≤ C*(log x-((h:ℝ)+1)*log 2) := by
    linarith only [mul_le_mul_of_nonneg_left h3 (mul_pos hc0 h2).le,
      mul_le_mul_of_nonneg_right hv' (log_nat_nonneg x)]
  by_contra good
  apply hcost.not_ge
  apply h4.trans
  simpa using lower_remaining hr ht hL hl.le hrel hp hp₀ hd hh htime hx' good
    (.nil x) w (by omega)

theorem lower_transfer (hr : 0 ≤ r) (ht : 0 ≤ t) (hL : 0 < L)
    (hrel : (1+L*log 3)*t = r)
    (hgap : L*log 2 < 1+p*(1+L*log 3))
    (hp₀ : 0 ≤ p) (hd : 0 < drift p)
    (hu : Tail t p) : Rare 1 (Fast r L) := by
  obtain ⟨c,hc,hbad⟩ := hu.cuts ht hd
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have h3 := log_pos (by norm_num : (1:ℝ)<3)
  obtain ⟨C,hl,hC⟩ := exists_between ((lt_div_iff₀ h2).mpr hgap)
  have hp := (lt_div_iff₀ h2).mp hC
  have hC' : 0 < 1+p-C*drift p := by
    unfold drift
    linarith only [hp,mul_le_mul_of_nonneg_right hl.le (mul_nonneg hp₀ h3.le)]
  have hC0 := hL.trans hl
  let ν := (C-L)/(4*C*log 2)
  have hv : 0 < ν := div_pos (sub_pos.mpr hl) (by positivity)
  have hv' : 4*C*ν*log 2 ≤ C-L := le_of_eq (by unfold ν; field_simp)
  have hrate : 0 < c*ν/2 := by positivity
  have hat := log_block_atTop hv
  have hlen : ∀ᶠ h : ℕ in atTop, C*log 2 ≤ (1+p-C*drift p)*h :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hC').eventually (eventually_ge_atTop _)
  refine rare_of_large (by decide) hrate ?_
  filter_upwards [hat.eventually hbad,hat.eventually hlen,
    hat.eventually (eventually_gt_atTop 0), log_block_upper hv, log_block_buffer hv hL,
    absorb_transfer (by decide : 0 < 1) hL.le hrate] with N hN htime hh hh2 hT ha
  let h := ⌈ν*log N⌉₊
  have hh1 : ν*log N ≤ h := Nat.le_ceil _
  have hB : ∀ M : ℕ, mass M (Cut t p h) ≤ ((M:ℝ)+(2^h:ℕ))*exp (-c*h) :=
    fun M => by simpa using hN M
  apply (mass_mono (Q := Hit (Cut t p h) ⌊L*log N⌋₊ (2^h)) le_rfl
    (fun x hx q => fast_hit hr ht hL hl hrel hp.le hp₀ hd hh htime hv hv' hh2 hx q.1 q.2)).trans
  apply (mass_hit (by positivity) hT (exp_pos _).le hB).trans
  have hlog : -c*h ≤ -(2*(c*ν/2))*rad 1 N := by
    rw [rad_one]
    linarith only [mul_le_mul_of_nonneg_left hh1 hc.le]
  have hf : (⌊L*log N⌋₊:ℝ) ≤ L*log N :=
    Nat.floor_le (mul_nonneg hL.le (log_nat_nonneg N))
  apply le_trans _ (ha L _ hL.le le_rfl hlog)
  gcongr

end Bounds.Price
