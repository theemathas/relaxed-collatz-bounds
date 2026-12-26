import Bounds.BudgetBlock
import Bounds.DensityOrdinary

/-! A finite policy with strict expected slack achieves both budgets
outside a stretched exponential exceptional set. Use a fixed number
of copies per stage proportional to the square root of log N. -/

noncomputable section
namespace Bounds.Budget
open Density Real Filter
open scoped Classical

theorem plans {K b : ℕ} {P : Policy b}
    (fin : ∀ x, 2 ≤ x → Within x 1 (K * (Nat.log 2 x)^2))
    {ν C ρ : ℝ} (hv : 0 < ν) (hc : 0 < C) (hr : 0 ≤ ρ)
    (hb : 0 < b) (h₁ : P.length < C*P.gain) (h₂ : P.exc < ρ*P.gain) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ N : ℕ in atTop,
    mass N (fun x => 0 < x ∧ ¬ Planned C ρ ((K*b^2)*⌈ν*rad 2 N⌉₊^2) x) ≤
      N*exp (-d*rad 2 N) := by
  obtain ⟨c,hc₀,h⟩ := rare_bad h₁ h₂
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have hd : 0 < c*ν/4 := by positivity
  have hu := rad_tendsto (by decide : 0 < 2)
  have ht := hu.const_mul_atTop hv
  refine ⟨c*ν/4,hd,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop (C*log 2)),
    absorb_transfer (by decide : 0<2) hc.le hd,
    hu.eventually (poly_exp 2 hc (mul_pos hv h2)),
    (hu.const_mul_atTop (mul_pos hc₀ hv)).eventually (eventually_ge_atTop 2)]
      with N hmin ha hD hz
  let n := ⌈ν*rad 2 N⌉₊
  have hn : ν*rad 2 N ≤ n := Nat.le_ceil _
  have hm : ν*rad 2 N ≤ (b*n:ℕ) :=
    hn.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left n hb))
  have hD' : ⌊C*log N⌋₊ ≤ 2^(b*n) := by
    rw [rad_pow (by decide)] at hD
    apply Nat.floor_le_of_le
    apply hD.trans
    push_cast
    have hg : exp ((b*n:ℕ)*log 2) = (2:ℝ)^(b*n) := by rw [exp_nat_mul,exp_log (by norm_num)]
    rw [←hg,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hm h2.le]
  have hs : (K*b^2)*⌈ν*rad 2 N⌉₊^2 = K*(b*n)^2 := by rw [mul_pow,← mul_assoc]
  rw [hs]
  apply (mass_planned hc.le hr (make_block (P:=P.copies n) hc hr (hmin.trans hm))
    (quadratic_finish fin (b*n)) (by positivity) hD' (exp_pos (1-c*n)).le
    (fun M => by simpa using h n M)).trans
  exact ha _ _ hc.le le_rfl (by linarith only [hz,mul_le_mul_of_nonneg_left hn hc₀.le])

private theorem buffer {K : ℕ} {L C ν : ℝ} (hc : C < L)
    (hv : 0 < ν) (hq : 8*K*ν^2 ≤ L-C) {N x : ℕ}
    (hn : 1 ≤ ν*rad 2 N) (hx : log N ≤ 2*log x) :
    (↑(K*⌈ν*rad 2 N⌉₊^2):ℝ) ≤ (L-C)*log x := by
  have h' : (⌈ν*rad 2 N⌉₊:ℝ) ≤ 2*(ν*rad 2 N) := by
    linarith only [hn,Nat.ceil_lt_add_one (mul_nonneg hv.le (rad_nonneg 2 N))]
  push_cast
  calc
    _ ≤ K*(2*(ν*rad 2 N))^2 := by gcongr
    _ = 4*K*ν^2*log N := by rw [← rad_pow (by decide : 0<2) N]; ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hq (log_nat_nonneg N),
        mul_le_mul_of_nonneg_left hx (sub_pos.mpr hc).le]

theorem upper {C ρ : ℝ} (hC : 0 < C) (hr : 0 < ρ) (hf : Feasible C ρ) :
    Rare 2 (fun x => ¬ Fits C ρ x) := by
  obtain ⟨b,P,hb,h₁,h₂⟩ := hf
  have hg := P.gain_pos hC hb h₁
  obtain ⟨U,hU,hU'⟩ := exists_between ((div_lt_iff₀ hg).mpr h₁)
  obtain ⟨V,h0,hV'⟩ := exists_between (max_lt hr ((div_lt_iff₀ hg).mpr h₂))
  obtain ⟨hv,hV⟩ := max_lt_iff.mp h0
  have hu : 0 < U := (div_pos (P.length_pos hb) hg).trans hU
  obtain ⟨K,hK⟩ := quadratic_within
  let J := K*b^2
  have hk : 0 < 8*((J:ℝ)+1) := by positivity
  have hsmall : 0 < min (C-U) (ρ-V) := lt_min (sub_pos.mpr hU') (sub_pos.mpr hV')
  obtain ⟨ν,hν,hν'⟩ := exists_between (lt_min zero_lt_one (div_pos hsmall hk))
  have h1 := hν'.trans_le (min_le_left _ _)
  have h2 := (lt_div_iff₀ hk).mp (hν'.trans_le (min_le_right _ _))
  have hq : 8*J*ν^2 ≤ min (C-U) (ρ-V) := by
    apply le_trans _ h2.le
    linarith only [mul_le_mul_of_nonneg_left h1.le (show 0 ≤ J*ν by positivity),hν]
  obtain ⟨d,hd,h⟩ := plans hK hν hu hv.le hb ((div_lt_iff₀ hg).mp hU) ((div_lt_iff₀ hg).mp hV)
  apply rare_of_large (by decide) hd
  filter_upwards [h,((rad_tendsto (by decide : 0<2)).const_mul_atTop hν).eventually
    (eventually_ge_atTop 1),eventually_gt_atTop 1] with N hN hn hN'
  apply le_trans _ hN
  apply mass_mono le_rfl
  intro x _ hx
  have hp : 0 < x := by
    by_contra! hz
    have := hx.1
    rw [show x=0 by omega,Nat.cast_zero,log_zero,mul_zero] at this
    exact (log_pos (by exact_mod_cast hN' : (1:ℝ) < N)).not_ge this
  refine ⟨hp,fun p => hx.2 (p.fit ?_ ?_)⟩
  · exact buffer hU' hν (hq.trans (min_le_left _ _)) hn hx.1
  exact buffer hV' hν (hq.trans (min_le_right _ _)) hn hx.1

end Bounds.Budget
