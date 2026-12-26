import Bounds.EntropyLogPrimitive
import Bounds.EntropyLogMean
import Bounds.EntropyLogDen
import Bounds.EntropyLogConclude

/-! Effective logarithmic separation of powers of two and three
from two integrals with a common logarithmic coefficient. -/

noncomputable section
namespace Bounds.Entropy.Logs
open Real

variable {a b L n D v : ℕ}

private lemma linear_form (hd : ∀ j, 0 < j → j ≤ 7*n → j ∣ D) (a b : ℕ) :
    ∃ z : ℤ, (D:ℝ)*((2*b-a:ℝ)*(antideriv n 3-antideriv n 2) +
      (a-b:ℝ)*(antideriv n 3-antideriv n 4)) =
      (D:ℝ)*(logCoeff n:ℝ)*(b*log 3-a*log 2)+z := by
  obtain ⟨z₂,h₂⟩ := endpoint hd (show 0<2 by decide) (by decide)
  obtain ⟨z₃,h₃⟩ := endpoint hd (show 0<3 by decide) (by decide)
  obtain ⟨z₄,h₄⟩ := endpoint hd (show 0<4 by decide) (by decide)
  refine ⟨(2*b-a:ℤ)*(z₃-z₂)+(a-b:ℤ)*(z₃-z₄),?_⟩
  have hl : log 4 = 2* log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
  push_cast at h₂ h₃ h₄ ⊢
  rw [hl] at h₄
  rw [←h₂,←h₃,←h₄]
  ring

/-- The effective linear form bound in the range b < a ≤ 2b. -/
theorem log_bound (hl : b < a) (ha : a ≤ 2*b) (hb : b ≤ 2^L)
    (hv : 234*L + 1500000 ≤ v) :
    1 < |(b:ℝ)*log 3 - a*log 2| * 2^v := by
  let m := 2*(L/6)+2003
  have hm : Odd m := ⟨L/6+1001,by unfold m; omega⟩
  obtain ⟨D,hD,hd,hs⟩ := scaled_denominator m
  obtain ⟨z,hz⟩ := linear_form hd a b
  obtain ⟨h₁,h₂,h₃,h₄⟩ :=
    mean_bounds (fun _ h => antideriv_deriv (11*m) h)
      ((show Odd 11 from ⟨5,rfl⟩).mul hm)
  have hA : 0 ≤ (2*b-a:ℝ) := sub_nonneg.mpr (by exact_mod_cast ha)
  have hB : 1 ≤ (a-b:ℝ) := by
    linarith only [show (b:ℝ)+1 ≤ a by exact_mod_cast hl]
  have hL : (2*b-a:ℝ)+(a-b:ℝ) ≤ 2^L := by
    linarith only [show (b:ℝ) ≤ 2^L by exact_mod_cast hb]
  exact obstruction hD hs hA hB hL (by unfold m; omega) (by unfold m; omega)
    h₁ h₂ h₃ h₄ (logCoeff_size _) hz


private lemma relative {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 2 ≤ t)
    (h : |x-y| * t ≤ y) : |log y - log x| * t ≤ 2 := by
  have ht' : 0 < t := by linarith only [ht]
  have h₁ : y ≤ 2*x := by
    linarith only [neg_le_abs (x-y),h,mul_le_mul_of_nonneg_left ht (abs_nonneg (x-y))]
  have h₂ (p q : ℝ) (hp : 0 < p) (hq : 0 < q) : (log p-log q)*q ≤ p-q := by
    have he := log_le_sub_one_of_pos (div_pos hp hq)
    rw [log_div hp.ne' hq.ne',le_sub_iff_add_le] at he
    linarith only [(le_div_iff₀ hq).mp he]
  rw [← le_div_iff₀ ht',abs_le]
  constructor
  · rw [neg_le,neg_sub,le_div_iff₀ ht']
    apply le_of_mul_le_mul_right _ hy
    linarith only [mul_le_mul_of_nonneg_right (h₂ x y hx hy) ht'.le,
      mul_le_mul_of_nonneg_right (le_abs_self (x-y)) ht'.le,h,hy]
  · rw [le_div_iff₀ ht']
    apply le_of_mul_le_mul_right _ hx
    linarith only [mul_le_mul_of_nonneg_right (h₂ y x hy hx) ht'.le,
      mul_le_mul_of_nonneg_right (neg_le_abs (x-y)) ht'.le,h,h₁]

/-- At most 234L + 1500000 bits of relative accuracy for b ≤ 2^L. -/
theorem bound (hb' : 0 < b) (hb : b ≤ 2^L) (hv : 234*L + 1500001 ≤ v)
    (a : ℕ) : (3:ℝ)^b < |(2:ℝ)^a - 3^b| * 2^v := by
  by_contra! h
  have hp : (4:ℝ) ≤ 2^v :=
    (show (4:ℝ) ≤ 2^2 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hu := (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans h
  have hl : b < a := by
    by_contra! ha
    have hq : (2:ℝ)^b * 3 ≤ (3:ℝ)^b * 2 := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb'.ne'
      rw [pow_succ,pow_succ]
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)≤3) n]
    linarith only [hu,hq,pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ha,
      neg_le_abs ((2:ℝ)^a-3^b),show (0:ℝ) < 3^b by positivity]
  have ha : a ≤ 2*b := by
    by_contra! ha
    have hq : (4:ℝ)^b ≤ 2^a := by
      rw [show (4:ℝ) = 2^2 by norm_num, ←pow_mul]
      exact pow_le_pow_right₀ (by norm_num) ha.le
    have h₀ : (3:ℝ)^b*4 ≤ (4:ℝ)^b*3 := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb'.ne'
      rw [pow_succ,pow_succ]
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) (by norm_num : (3:ℝ)≤4) n]
    linarith only [hu,h₀,hq,le_abs_self ((2:ℝ)^a-3^b),show (0:ℝ) < 3^b by positivity]
  have hq := relative (by positivity) (by positivity) (by linarith only [hp]) h
  rw [log_pow,log_pow,show v=v-1+1 by omega,pow_succ] at hq
  linarith only [hq,log_bound (v := v-1) hl ha hb (by omega)]

end Bounds.Entropy.Logs
