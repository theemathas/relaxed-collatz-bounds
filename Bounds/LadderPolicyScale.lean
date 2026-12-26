import Bounds.LadderPolicyMean
import Bounds.EntropyBias

/-!
# The expected first block is centered at the benchmark

The scale shift is affine in the sampled duration up to integer rounding.
Its centered first moment is negligible even after truncating the clock.
-/

noncomputable section
namespace Bounds.Plan
open Real Density Finset Clock Resample Variable Filter
open scoped Classical

variable {N M d s R : ℕ} {A : ℝ}

theorem rounded (h : Clock.Step N M d s ε) (he : M = nextN N d s) :
    log N+d*log 3-s*log 2 ≤ log M+1/M := by
  have hn := h.hn
  have hm := h.hm
  have ht : 3^d*N ≤ 2^s*(M+1) := by
    rw [he]
    exact (Nat.lt_mul_div_succ _ (by positivity : 0<2^s)).le
  have hl := log_le_log (by positivity) ((Nat.cast_le (α:=ℝ)).mpr ht)
  push_cast at hl
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow] at hl
  have hh := log_le_sub_one_of_pos (show 0 < ((M:ℝ)+1)/M by positivity)
  rw [log_div (by positivity) (by positivity),add_div,div_self (by positivity : (M:ℝ)≠0)] at hh
  linarith only [hl,hh]

def adjust (d s : ℕ) :=
  (1-rate*log 2)*((s:ℝ)-2*d)

theorem one_step (sz : Size N d) (hs : s ∈ times d)
    (hg : 2*(d:ℝ)^3 ≤ 2^d) :
    |(s:ℝ)+d+rate*log (nextN N d s)-(rate*log N + adjust d s)| ≤ 30/(d:ℝ)^3 := by
  let M := nextN N d s
  have h := Clock.step sz (le_refl ε) hs rfl
  have hb : Band d M := .next h
  have hd : (0:ℝ)<d := by exact_mod_cast sz.hd
  have h₁ : (d:ℝ)^3 ≤ M := by
    have hm : (2:ℝ)^d ≤ M := by
      exact_mod_cast (Nat.le_mul_of_pos_left _
        (by positivity : 0 < 2^(150*d))).trans hb.large
    linarith only [hm,hg,pow_nonneg hd.le 3]
  have h₂ := (logs sz hs rfl).2.1
  have h₃ := rounded h rfl
  have h₄ := rate_eq
  unfold β at h₄
  have h₅ : rate*(1/M) ≤ 30/(d:ℝ)^3 := by
    rw [←mul_div_assoc,mul_one]
    apply le_trans (div_le_div_of_nonneg_right rate_le (Nat.cast_nonneg M))
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h₁
  change |(s:ℝ)+d+rate*log M-(rate*log N+adjust d s)| ≤ _
  change log M ≤ _ at h₂
  change _ ≤ log M+1/M at h₃
  unfold adjust
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₃ rate_pos.le,congrArg (·*(d:ℝ)) h₄,h₅]
  linarith only [mul_le_mul_of_nonneg_left h₂ rate_pos.le,congrArg (·*(d:ℝ)) h₄,
    show 0 ≤ 30/(d:ℝ)^3 by positivity]

theorem weight_abs (d : ℕ) (f : ℕ → ℝ) (ha : 0 ≤ A)
    (h : ∀ s ∈ times d, |f s| ≤ A) :
    |∑ s ∈ times d, prob d s*f s| ≤ A := by
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ s ∈ times d, prob d s*A)
  · apply sum_le_sum
    intro s hs
    rw [abs_mul,abs_of_nonneg (prob_nn ..)]
    exact mul_le_mul_of_nonneg_left (h s hs) (prob_nn ..)
  rw [←sum_mul]
  exact mul_le_of_le_one_left ha (total_le d)

theorem adjusted (hd : (1:ℝ) ≤ d) (hb : |∑ s ∈ times d,
    prob d s*((s:ℝ)-2*d)| ≤ 1/(d:ℝ)^5) :
    |∑ s ∈ times d, prob d s*adjust d s| ≤ 31/(d:ℝ)^3 := by
  have hm : ∀ s, prob d s*adjust d s =
      (1-rate*log 2)*(prob d s*((s:ℝ)-2*d)) := fun s => by unfold adjust; ring
  simp_rw [hm]
  rw [←mul_sum,abs_mul]
  have h₁ : |1-rate*log 2| ≤ 31 := by
    apply abs_le.mpr
    have ht := mul_le_mul_of_nonneg_left log2_bounds.2 rate_pos.le
    have hv := mul_le_mul_of_nonneg_left log2_bounds.1 rate_pos.le
    constructor <;> linarith only [rate_pos,rate_le,ht,hv]
  apply (mul_le_mul h₁ hb (abs_nonneg _) (by positivity)).trans
  have hp := zero_lt_one.trans_le hd
  rw [←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ hd (by decide))

theorem missing (sz : Size N d) (hf : Full d ε (1/(d:ℝ)^8)) :
    |(∑ s ∈ times d, prob d s)*(rate*log N)-rate*log N| ≤ 60000/(d:ℝ)^3 := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast sz.hd
  have hd' := zero_lt_one.trans_le hd
  have hr := mul_nonneg rate_pos.le (log_nat_nonneg N)
  have hl : 1-1/(d:ℝ)^8 ≤ ∑ s ∈ times d, prob d s := hf
  rw [abs_of_nonpos (by linarith only [mul_le_mul_of_nonneg_right (total_le d) hr] :
    (∑ s ∈ times d, prob d s)*(rate*log N)-rate*log N ≤ 0)]
  apply le_trans (b:=1/(d:ℝ)^8*(rate*log N))
  · linarith only [mul_le_mul_of_nonneg_right hl hr]
  have h₁ : rate*log N ≤ 60000*d := by
    linarith only [mul_le_mul_of_nonneg_right rate_le (log_nat_nonneg N),sz.hi]
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans
  field_simp
  linarith only [one_le_pow₀ hd (n:=4)]

theorem weighted (sz : Size N d) (hr : 0 ≤ A)
    (hs : ∀ s ∈ times d, |avg (nextN N d s) R-rate*log (nextN N d s)| ≤ A)
    (hg : 2*(d:ℝ)^3 ≤ 2^d) :
    |predict N R d - ∑ s ∈ times d, prob d s*(rate*log N+adjust d s)| ≤ A+30/(d:ℝ)^3 := by
  rw [predict,←sum_sub_distrib]
  simp_rw [←mul_sub]
  apply weight_abs d _ (by positivity)
  intro s h
  have he := abs_le.mp (one_step sz h hg)
  have hv := abs_le.mp (hs s h)
  apply abs_le.mpr
  constructor <;> linarith only [he.1,he.2,hv.1,hv.2]

theorem telescope (R : ℕ) (hr : 1 ≤ R) :
    ∀ᶠ d : ℕ in atTop, ∀ N : ℕ, Size N d → ∀ A : ℝ, 0 ≤ A →
      (∀ s ∈ times d, |avg (nextN N d s) R-rate*log (nextN N d s)| ≤ A) →
      |avg N R-rate*log N| ≤ A+10^6/(d:ℝ)^3 := by
  filter_upwards [Resample.full 8 ep,Resample.large 3,Resample.bias ep,precise R hr]
    with d hf hg hb hu N sz A ha hs
  have hd : (1:ℝ) ≤ d := by exact_mod_cast sz.hd
  have h₁ := abs_le.mp (weighted sz ha hs hg)
  have h₂ := abs_le.mp (adjusted hd hb)
  have h₃ := abs_le.mp (missing sz hf.1)
  have h₄ := abs_le.mp (hu N sz)
  simp only [mul_add,sum_add_distrib,←sum_mul] at h₁
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ ⊢
  apply abs_le.mpr
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,
    show (0:ℝ) ≤ ((d:ℝ)^3)⁻¹ by positivity]

#print axioms telescope
end Bounds.Plan
