import Bounds.LiftCredit
import Bounds.ProgressTest

/-! Comparing progression failure to the ambient failure with an
inverse power error at any desired exponent. -/
noncomputable section
namespace Bounds.Progress
open Resample Tao Finset Real Filter
open scoped Classical

variable {N r e A a z : ℕ} {C : ℝ}

theorem sum_mass (hN : 2^(1000*r) ≤ N) (hr : 1 ≤ r)
    (hg : 2*(r:ℝ)^A ≤ 2^r) (ht : Full r 1 (1/(r:ℝ)^A))
    (e : ℕ) (P : ℕ → ℕ → Prop) :
    1 - 2/(r:ℝ)^A ≤ sumAt N r e P (good r 1) +
        sumAt N r e (fun b y => ¬P b y) (good r 1) := by
  let T := good r 1
  have hn : 0<N := lt_of_lt_of_le (by positivity) hN
  have hu := clock_upper r 1
  apply le_trans (b:=(∑ t ∈ T, prob (r) t) * (1-1/(r:ℝ)^A))
  · rw [show 2/(r:ℝ)^A = 2*(1/(r:ℝ)^A) by ring]
    change (∑ t ∈ T, prob (r) t) ≤ 1 at hu
    change 1-1/(r:ℝ)^A ≤ ∑ t ∈ T, prob (r) t at ht
    linarith only [ht,mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1/(r:ℝ)^A)]
  rw [sumAt,sumAt,←add_div,←sum_add_distrib,sum_mul,div_eq_mul_inv _ (↑(3^e*N:ℕ):ℝ),sum_mul]
  refine sum_le_sum fun b hb => ?_
  have h := mem_range.mp (mem_filter.mp hb).1
  apply le_trans (mul_le_mul_of_nonneg_left
    (span_good (b:=b) hN hr hg (by omega)) (prob_nn r b))
  rw [stack_total,prob]
  push_cast
  field_simp
  exact le_rfl

theorem after_clock (hN : 2^(1000*r) ≤ N) (e : ℕ) :
    ∀ b ∈ good r 1, (b:ℝ)+r ≤ Real.log (3^e*N:ℕ) / 10 := by
  intro b hb
  have ht : (2:ℝ)^(1000*r) ≤ ↑(3^e*N:ℕ) := by
    exact_mod_cast hN.trans (Nat.le_mul_of_pos_left _ (by positivity : 0<3^e))
  have hh := log_le_log (by positivity) ht
  rw [log_pow] at hh
  have h : (b:ℝ) < 3*r := by exact_mod_cast mem_range.mp (mem_filter.mp hb).1
  rw [Nat.cast_mul,Nat.cast_ofNat] at hh
  linarith only [h,hh,Nat.cast_nonneg (α:=ℝ) r,
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) r)]

theorem gap {B : ℕ} {K : ℝ} (hl : Lift (A+1) B K) (hk : 0<K)
    (hN : 2^(1000*r) ≤ N) (hr : 1 ≤ r)
    (hg : 2*(r:ℝ)^A ≤ 2^r) (ht : Full r 1 (1/(r:ℝ)^A))
    (he : 1 ≤ e) (hb : B*e ≤ r) (ha : a < 3^e) (C : ℝ) (z : ℕ) :
    failure C N e a z ≤ fail C z (3^e*N) + (2+3*K)/(r:ℝ)^A := by
  have hn : 0<N := lt_of_lt_of_le (by positivity) hN
  have hu := sum_upper hl he hb hr hn ha C z (good r 1)
  have hv := sum_fail hr (after_clock hN e) C z
  have hm := sum_mass hN hr hg ht e (land (3^e*N) r z C)
  have h₀ : (0:ℝ)<r := by exact_mod_cast hr
  have hw : ((good r 1).card:ℝ)*(K/(r:ℝ)^(A+1)) ≤ 3*K/(r:ℝ)^A := by
    have h₁ : ((good r 1).card:ℝ) ≤ 3*r := by
      exact_mod_cast (card_filter_le (range (3*r)) _).trans_eq (card_range _)
    apply (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ K/(r:ℝ)^(A+1))).trans
    rw [pow_succ]
    exact le_of_eq (by field_simp)
  rw [add_div]
  linarith only [hu,hv,hm,hw,complement C N e a z hn]

theorem uniform (A : ℕ) : ∃ B : ℕ, 0<B ∧ ∃ K : ℝ, 0<K ∧
    ∀ᶠ N : ℕ in atTop, ∀ e a : ℕ, B*e ≤ scale N → a < 3^e →
      ∀ C z, failure C N e a z ≤ fail C z (3^e*N) + K/(scale N:ℝ)^A := by
  obtain ⟨B,hb,K,hk,h⟩ := extra_projected decay (A+1)
  refine ⟨B,hb,2+3*K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1, high_scale.eventually (eventually_ge_atTop 1),
    high_scale.eventually (large A),high_scale.eventually (full A (by norm_num : (0:ℝ)<1))]
    with N hn hd hg hf e a he ha C z
  cases e with
  | zero =>
    rw [pow_zero] at ha
    have : a = 0 := by omega
    simp [this,failure,fail]; positivity
  | succ e => exact gap h hk (high_size N hn) hd hg hf.1 (by omega) he ha C z

#print axioms uniform
end Bounds.Progress
