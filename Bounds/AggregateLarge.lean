import Bounds.AggregateSmall

/-! Large moment scale s = l²b. The price tends to 3L/l and each
split now recovers a price gap of order 1/(ls). Paying the resulting
factor s costs just one logarithmic correction to a linear envelope. -/

noncomputable section
namespace Bounds.Aggregate
open Density Real Finset

variable {b j : ℕ} {C B L K l s u v : ℝ}

def price (L l s : ℝ) := L/l*(3-1/(100*s))

def envelope (K s : ℝ) := K*s-log s-1000

theorem mid_scale (hj : j ∈ middle b) (l : ℝ) :
    l^2*b ≤ 100*(l^2*j) ∧ 100*(l^2*j) ≤ 99*(l^2*b) := by
  have hi := mid_iff.mp hj
  have h₁ : (b:ℝ) ≤ 100*j := by exact_mod_cast hi.2.1
  have h₂ : 100*(j:ℝ) ≤ 99*b := by exact_mod_cast (show 100*j ≤ 99*b by omega)
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg l)]
  linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg l)]

theorem price_min (hL : 0 < L) (hl : 0 < l) (hs : 1 ≤ 100*s) :
    L/l ≤ price L l s := by
  have h : 1/(100*s) ≤ 1 := (div_le_one (by linarith)).mpr hs
  unfold price
  exact le_mul_of_one_le_right (by positivity) (by linarith)

theorem price_max (hL : 0 < L) (hl : 0 < l) (hs : 0 < s) :
    price L l s ≤ 3*L/l := by
  unfold price
  rw [mul_comm (3:ℝ) L,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

theorem price_gap (hL : 20000 ≤ L) (hl : 0 < l) (hu : 0 < u)
    (hi : 100*u ≤ 99*s) :
    2*(1/s) ≤ l*(price L l s - price L l u) := by
  have hs : 0 < s := by linarith only [hu,hi]
  unfold price
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (show u ≤ s by linarith)
    (show 0 ≤ L-20000 by linarith),hi,hu]

theorem envelope_lower (hB : 1000 ≤ B) (hK : 100000*B ≤ K)
    (hs : 1 ≤ 100*s) :
    B*(3+s)+200 ≤ envelope K s := by
  have h : 0 < s := by linarith only [hs]
  have h' : 1000*s ≤ B*s := mul_le_mul_of_nonneg_right hB h.le
  unfold envelope
  linarith only [log_le_sub_one_of_pos h,hB,h',
    mul_le_mul_of_nonneg_right hK h.le,mul_le_mul_of_nonneg_left hs (show 0 ≤ B by linarith)]

theorem log_scale (hs : 0 < s) (hi : s ≤ 100*u) :
    log s ≤ 100 + log u := by
  have hu : 0 < u := by linarith
  have h := log_le_log hs hi
  rw [log_mul (by norm_num) hu.ne'] at h
  linarith only [h,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]

theorem envelope_split (K : ℝ) (hs : 0 < s) (hi : s ≤ 100*u) (hk : s ≤ 100*v)
    (he : u+v = s) :
    exp (envelope K u + envelope K v) ≤ (1/s)*exp (envelope K s-200) := by
  rw [one_div,←exp_log hs,←exp_neg,←exp_add,exp_le_exp]
  unfold envelope
  rw [exp_log hs]
  linarith only [log_scale hs hi,log_scale hs hk,congrArg (K*·) he]

theorem at_boundary (hF : Family C) (hC : 1 ≤ C) (hB : C+1000 ≤ B)
    (hK : 100000*B ≤ K) (hL : 400*exp (10*B) ≤ L) (hl : 0 < l)
    (hs : 1 ≤ 100*(l^2*b)) (hs' : l^2*b ≤ 1) :
    Estimate b (price L l (l^2*b)) l (envelope K (l^2*b)) := by
  have hL' : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hb : 0 < b := by
    by_contra! hb
    norm_num [Nat.eq_zero_of_le_zero hb] at hs
  have h : l*√(b:ℝ) ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    simpa [mul_pow,sq_sqrt (by positivity : 0 ≤ (b:ℝ))] using hs'
  apply (small hF hC hB hL hb hl).weaken (by positivity) hl.le _ _
  · apply le_trans _ (price_min hL' hl hs)
    rw [le_div_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_left h hL'.le]
  linarith only [envelope_lower (by linarith : 1000 ≤ B) hK hs]

theorem large (hF : Family C) (hC : 1 ≤ C) (hB : C+1000 ≤ B)
    (hK : 100000*B ≤ K) (hL : 400*exp (10*B) ≤ L) (hl : 0 < l)
    (hs : 1 ≤ 100*(l^2*b)) :
    Estimate b (price L l (l^2*b)) l (envelope K (l^2*b)) := by
  have hB' : 1000 ≤ B := by linarith only [hC,hB]
  have hL' : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hL'' : 20000 ≤ L := by linarith only [hL,hB',add_one_le_exp (10*B)]
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hs' : l^2*b ≤ 1
    · exact at_boundary hF hC hB hK hL hl hs hs'
    have hp : 0 < l^2*b := by linarith only [hs]
    have ht : 0 ≤ price L l (l^2*b) := le_trans (by positivity) (price_min hL' hl hs)
    have hn := envelope_lower hB' hK hs
    by_cases hb : b < 1000
    · apply (tiny ht hl hB' hb).weaken ht hl.le le_rfl
      linarith only [hn,hB']
    apply step (T:=fun j => price L l (l^2*j)) (U:=fun j => envelope K (l^2*j))
      hF hC (le_of_not_gt hb) ht hl (by positivity : 0 < 1/(l^2*b))
    · linarith only [hn,hB',hB,mul_nonneg (show 0 ≤ B-C by linarith) hp.le]
    · intro j hj
      have h := mid_scale hj l
      have hj' : 1 ≤ 100*(l^2*j) := by linarith only [hs',h.1]
      exact ⟨le_trans (by positivity) (price_min hL' hl hj'),
        price_gap hL'' hl (by linarith only [hj']) h.2,ih j (mid_iff.mp hj).1 hj'⟩
    intro j hj
    apply envelope_split K hp (mid_scale hj l).1 (mid_scale (mid_flip hj) l).1
    rw [Nat.cast_sub (mid_iff.mp hj).1.le]
    ring

end Bounds.Aggregate
