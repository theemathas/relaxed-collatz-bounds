import Bounds.DensityCrossing
import Bounds.DensitySharp

/-! From exponential lower deviations on unbiased prefixes to a
uniform lower bound on costs in natural density. -/

noncomputable section
namespace Bounds.Density
open RelaxedCollatz Real Finset Filter
open scoped Classical

def Unlikely (limited : Bool) (p ω : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℕ in atTop, ∀ M : ℕ,
    mass M (Cheap limited p ω h) ≤ ((M:ℝ)+2^h)*exp (-c*h)

@[simp] theorem rad_one (N : ℕ) : rad 1 N = log N := by simp [rad]

theorem log_tendsto_nat : Tendsto (fun N : ℕ => log N) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem log_block_atTop {ν : ℝ} (hv : 0 < ν) :
    Tendsto (fun N : ℕ => ⌈ν*log N⌉₊) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(log_tendsto_nat.const_mul_atTop hv).eventually
    (eventually_ge_atTop (b:ℝ))] with N h
  exact Nat.cast_le (α:=ℝ) |>.mp (h.trans (Nat.le_ceil _))

theorem log_block_upper {ν : ℝ} (hv : 0 < ν) :
    ∀ᶠ N : ℕ in atTop, (⌈ν*log N⌉₊:ℝ)+1 ≤ 2*ν*log N := by
  filter_upwards [(log_tendsto_nat.const_mul_atTop hv).eventually
    (eventually_ge_atTop 2)] with N h
  change 2 ≤ ν*log N at h
  linarith [Nat.ceil_lt_add_one (mul_nonneg hv.le (log_nat_nonneg N))]

theorem log_block_buffer {ν L : ℝ} (hv : 0 < ν) (hl : 0 < L) :
    ∀ᶠ N : ℕ in atTop, ⌊L*log N⌋₊ ≤ 2^⌈ν*log N⌉₊ := by
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [log_tendsto_nat.eventually (poly_exp 1 hl (mul_pos hv h2))] with N h
  rw [pow_one] at h
  apply Nat.floor_le_of_le
  apply h.trans
  push_cast
  have hc := mul_le_mul_of_nonneg_right (Nat.le_ceil (ν*log N)) h2.le
  rw [← exp_log (by norm_num : (0:ℝ)<2)] -- applied to both occurrences
  rw [log_exp,← exp_nat_mul,exp_le_exp]
  linarith only [hc]

private theorem fast_hit {limited : Bool} {L C ν p ω : ℝ} {N x h : ℕ}
    (hl : 0 < L) (hc : L < C) (hv : 0 < ν) (hv' : 4*C*ν*log 2 ≤ C-L)
    (hp : 0 ≤ p) (hd : 0 < drift p) (hw : 0 < ω)
    (hh : 0 < h) (ht : C*log 2 ≤ (1+p-C*drift p)*h)
    (hh1 : ν*log N ≤ h) (hh2 : (h:ℝ)+1 ≤ 2*ν*log N)
    (hx : x < N) (hlog : log N ≤ 2*log x) (q : Fast limited L (ω*ν) x) :
    Hit (Cheap limited p ω h) ⌊L*log N⌋₊ (2^h) x := by
  obtain ⟨a,b,e,t,he,hcost⟩ := q
  have hx' : 0 < x := by
    by_contra! h
    rw [show x = 0 by omega,Nat.cast_zero,log_zero,mul_zero] at hcost
    exact hcost.not_ge (by positivity)
  have h1 := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr hx') (Nat.cast_le.mpr hx.le)
  have hT : a+b ≤ ⌊L*log N⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_add]
    exact hcost.le.trans (mul_le_mul_of_nonneg_left h1 hl.le)
  have hf (u : limited) : (e:ℝ) ≤ ω*h := by
    apply (he u).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h1 hv.le).trans hh1) hw.le
  have hc0 := hl.trans hc
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have h3 : (h:ℝ)+1 ≤ 4*ν*log x := by
    linarith only [hh2,mul_le_mul_of_nonneg_left hlog hv.le]
  have h4 : L*log x ≤ C*(log x-((h:ℝ)+1)*log 2) := by
    linarith only [mul_le_mul_of_nonneg_left h3 (mul_pos hc0 h2).le,
      mul_le_mul_of_nonneg_right hv' (log_nat_nonneg x)]
  by_contra good
  exact hcost.not_ge (h4.trans (lower_no_hit hc0.le hp hd hh ht hx' good t hf hT))

theorem lower_transfer {limited : Bool} {p L ω : ℝ} (hl : 0 < L)
    (hp : 0 ≤ p) (hd : 0 < drift p) (hprice : L*drift p < 1+p)
    (hw : 0 < ω) (bad : Unlikely limited p ω) :
    ∃ η : ℝ, 0 < η ∧ Rare 1 (Fast limited L η) := by
  obtain ⟨c,hc,hbad⟩ := bad
  obtain ⟨C,hLC,hC⟩ := exists_between ((lt_div_iff₀ hd).mpr hprice)
  have hC' : 0 < 1+p-C*drift p := sub_pos.mpr ((lt_div_iff₀ hd).mp hC)
  have hC0 := hl.trans hLC
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  let ν := (C-L)/(4*C*log 2)
  have hv : 0 < ν := div_pos (sub_pos.mpr hLC) (by positivity)
  have hv' : 4*C*ν*log 2 ≤ C-L := le_of_eq (by unfold ν; field_simp)
  have hr : 0 < c*ν/2 := by positivity
  have hat := log_block_atTop hv
  have hlen : ∀ᶠ h : ℕ in atTop, C*log 2 ≤ (1+p-C*drift p)*h :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hC').eventually (eventually_ge_atTop _)
  refine ⟨ω*ν,mul_pos hw hv,rare_of_large (by decide) hr ?_⟩
  filter_upwards [hat.eventually hbad,hat.eventually hlen,
    hat.eventually (eventually_gt_atTop 0), log_block_upper hv, log_block_buffer hv hl,
    absorb_transfer (by decide : 0<1) hl.le hr] with N hN ht hh hh2 hT ha
  let h := ⌈ν*log N⌉₊
  have hh1 : ν*log N ≤ h := Nat.le_ceil _
  have hB : ∀ M : ℕ, mass M (Cheap limited p ω h) ≤ ((M:ℝ)+(2^h:ℕ))*exp (-c*h) :=
    fun M => by simpa using hN M
  apply (mass_mono (Q := Hit (Cheap limited p ω h) ⌊L*log N⌋₊ (2^h)) le_rfl
    (fun x hx p' => fast_hit hl hLC hv hv' hp hd hw hh ht hh1 hh2 hx p'.1 p'.2)).trans
  apply (mass_hit (by positivity) hT (exp_pos _).le hB).trans
  have hlog : -c*h ≤ -(2*(c*ν/2))*rad 1 N := by
    rw [rad_one]
    linarith only [mul_le_mul_of_nonneg_left hh1 hc.le]
  have hf : (⌊L*log N⌋₊:ℝ) ≤ L*log N :=
    Nat.floor_le (mul_nonneg hl.le (log_nat_nonneg N))
  apply le_trans _ (ha L _ hl.le le_rfl hlog)
  gcongr

end Bounds.Density
