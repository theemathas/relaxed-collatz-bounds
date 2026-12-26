import Bounds.LiftTest
import Mathlib.Data.Nat.Choose.Central

/-! A common block of clocks near the means has positive mass under
each of two negative binomial laws with comparable parameters. -/
noncomputable section
namespace Bounds.Basin
open Finset Tao Resample
open scoped Classical

private theorem word_count (s d : ℕ) :
    (words (s+1) (d+1)).card = s.choose d := by
  induction s generalizing d with
  | zero =>
    rw [words_succ,card_union_of_disjoint (disjoint_succ ..),card_image_of_injOn (inj_succ ..)]
    cases d <;> simp
  | succ s ih =>
    rw [words_succ,card_union_of_disjoint (disjoint_succ ..),card_image_of_injOn (inj_succ ..)]
    cases d with
    | zero => simp [ih]
    | succ d => rw [ih,ih,Nat.choose_succ_succ,add_comm]

private theorem central_formula {d : ℕ} (hd : 0 < d) :
    prob d (2*d) = (d.centralBinom:ℝ) / (2 * 2^(2*d)) := by
  cases d with
  | zero => contradiction
  | succ d =>
    have h : (d+1).centralBinom = 2 * (2*d+1).choose d := by
      unfold Nat.centralBinom
      rw [show 2*(d+1) = (2*d+1)+1 by omega, Nat.choose_succ_succ',
        ←Nat.choose_symm (show d+1 ≤ 2*d+1 by omega),show 2*d+1-(d+1)=d by omega,←two_mul]
    rw [prob,h,show 2*(d+1) = (2*d+1)+1 by omega,word_count]
    push_cast
    ring

private theorem central_bound (d : ℕ) (hd : 0 < d) :
    1 ≤ 16*(d:ℝ)*(prob d (2*d))^2 := by
  induction d,hd using Nat.le_induction with
  | base => rw [central_formula (by decide)]; norm_num [Nat.centralBinom,Nat.choose]
  | succ d hd ih =>
    have h : 2*((d:ℝ)+1)*prob (d+1) (2*(d+1)) = (2*d+1)*prob d (2*d) := by
      rw [central_formula (by omega),central_formula hd,
        show 2*(d+1) = 2*d+2 by omega,pow_add]
      have e := congrArg (fun x : ℕ => (x:ℝ)) (Nat.succ_mul_centralBinom_succ d)
      push_cast at e
      field_simp
      linarith only [e]
    push_cast
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<(d:ℝ)+1)
    linarith only [congrArg (·^2) h, mul_le_mul_of_nonneg_left ih
      (by positivity : (0:ℝ) ≤ (d:ℝ)+1),sq_nonneg (prob d (2*d))]

private theorem next_formula {d : ℕ} (hd : 0 < d) (i : ℕ) :
    2*((d:ℝ)+i+1)*prob d (2*d+(i+1)) = (2*d+i)*prob d (2*d+i) := by
  cases d with
  | zero => contradiction
  | succ d =>
    let n := 2*d+i+1
    have he : (n.choose d:ℝ)*((n:ℝ)+1) = ((n+1).choose d:ℝ)*((d:ℝ)+1+i+1) := by
      have hu := Nat.choose_mul_succ_eq n d
      rw [show n+1-d=d+1+i+1 by unfold n; omega] at hu
      exact_mod_cast hu
    rw [prob,prob,←add_assoc,show 2*(d+1)+i=n+1 by unfold n;omega,
      word_count,word_count,pow_succ _ (n+1),
      show 2*((d+1:ℕ):ℝ)+(i:ℝ)=(n:ℝ)+1 by unfold n;push_cast;ring]
    push_cast
    field_simp
    linarith only [he]

private theorem point_bound (d : ℕ) (hd : 0 < d) (i : ℕ) :
    ((d:ℝ)-i*(i+1:ℝ))*prob d (2*d) ≤ d*prob d (2*d+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have he := next_formula hd i
    have hp := prob_nn d (2*d)
    push_cast
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2*((d:ℝ)+i+1))
    linarith only [mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ)≤2*d+i),
      congrArg ((d:ℝ)*·) he, show 0 ≤ (i:ℝ)^3 * prob d (2*d) by positivity,
      show 0 ≤ (i:ℝ)^2 * prob d (2*d) by positivity, show 0 ≤ (i:ℝ) * prob d (2*d) by positivity,
      show 0 ≤ (d:ℝ)*i*prob d (2*d) by positivity, show 0 ≤ (d:ℝ)*prob d (2*d) by positivity,hp]

theorem central {d I i : ℕ} (hI : 0 < I)
    (hl : 100*I^2 ≤ d) (hu : d ≤ 800*I^2) (hi : i ≤ 2*I) :
    2*d+i ∈ good d (1/10) ∧ 1/(300*(I:ℝ)) ≤ prob d (2*d+i) := by
  have ha : I ≤ I^2 := by nlinarith
  have hd : 0 < d := by omega
  have hj : 10*i ≤ d := by omega
  constructor
  · refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    push_cast
    rw [add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg _)]
    linarith only [show 10*(i:ℝ) ≤ d by exact_mod_cast hj]
  have hlt : 2*(i:ℝ)*(i+1:ℝ) ≤ d := by
    exact_mod_cast (show 2*i*(i+1) ≤ d by nlinarith)
  have hP := prob_nn d (2*d)
  have h₁ : prob d (2*d) ≤ 2*prob d (2*d+i) := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<d)
    linarith only [point_bound d hd i,mul_le_mul_of_nonneg_right hlt hP]
  have h₂ : 1 ≤ 150*(I:ℝ)*prob d (2*d) := by
    by_contra! hh
    have hm := mul_self_lt_mul_self (by positivity) hh
    have h₃ : 16*(d:ℝ) ≤ (150*(I:ℝ))^2 := by
      exact_mod_cast (show 16*d ≤ (150*I)^2 by nlinarith)
    linarith only [mul_le_mul_of_nonneg_right h₃ (sq_nonneg (prob d (2*d))),
      central_bound d hd,hm]
  rw [div_le_iff₀ (by positivity)]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) I)]

end Bounds.Basin
