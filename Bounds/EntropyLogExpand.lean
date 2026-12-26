import Bounds.EntropyLogShape

/-! The Laurent expansion of the rational kernel. Clearing powers of
the three endpoint denominators requires no additional factor. -/

noncomputable section
namespace Bounds.Entropy.Logs
open Finset

abbrev Terms (n : ℕ) := Fin (4*n+1) × Fin (5*n+1) × Fin (3*n+1)

variable {n : ℕ}

def factor (d : ℕ) (i : Fin (n+1)) : ℤ := (-(d:ℤ))^(n-i.val)*n.choose i.val

def coef (p : Terms n) : ℤ :=
  factor 2 p.1 * factor 3 p.2.1 * factor 4 p.2.2

def degree (p : Terms n) : ℕ := p.1.val + p.2.1.val + p.2.2.val

def power (p : Terms n) : ℤ := (degree p : ℤ) - (5*n:ℕ)

private lemma binomial (x : ℝ) (d n : ℕ) :
    ∑ i : Fin (n+1), (factor d i:ℝ) * x^i.val = (x-d)^n := by
  rw [sub_eq_add_neg,add_pow,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  unfold factor
  push_cast
  ring

private lemma magnitudes (d n : ℕ) :
    ∑ i : Fin (n+1), |factor d i| = (1+(d:ℤ))^n := by
  rw [add_pow,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp [factor,abs_mul,abs_pow]

lemma coef_sum (n : ℕ) :
    ∑ p : Terms n, |coef p| ≤ (2:ℤ)^(27*n) := by
  have he : (∑ p : Terms n, |coef p|) =
      (3:ℤ)^(4*n) * 4^(5*n) * 5^(3*n) := by
    have h₂ := magnitudes 2 (4*n)
    have h₃ := magnitudes 3 (5*n)
    have h₄ := magnitudes 4 (3*n)
    push_cast at h₂ h₃ h₄
    rw [←h₂,←h₃,←h₄,mul_assoc]
    simp only [Fintype.sum_prod_type,coef,abs_mul,sum_mul]
    simp only [mul_sum,mul_assoc]
  rw [he,show 27*n=2*(4*n)+2*(5*n)+3*(3*n) by ring,pow_add,pow_add,
    pow_mul (2:ℤ) 2,pow_mul (2:ℤ) 2,pow_mul (2:ℤ) 3]
  gcongr <;> norm_num

lemma expansion {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∑ p : Terms n, (coef p:ℝ)*x^(power p) = shape x ^ n := by
  have he : (∑ p : Terms n, (coef p:ℝ)*x^(degree p)) =
      (x-2)^(4*n) * (x-3)^(5*n) * (x-4)^(3*n) := by
    have h₂ := binomial x 2 (4*n)
    have h₃ := binomial x 3 (5*n)
    have h₄ := binomial x 4 (3*n)
    push_cast at h₂ h₃ h₄
    rw [←h₂,←h₃,←h₄,mul_assoc]
    simp only [Fintype.sum_prod_type,coef,degree,Int.cast_mul,pow_add,sum_mul]
    simp only [mul_sum,mul_assoc]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    ring
  simp only [power,zpow_sub₀ hx.ne',zpow_natCast,←mul_div_assoc]
  rw [shape,div_pow]
  simp only [div_eq_mul_inv,←sum_mul,he,mul_pow,pow_mul]

lemma power_size (p : Terms n) : (power p).natAbs ≤ 7*n := by
  unfold power degree
  omega

private lemma scaled_factor (d r : ℕ) (hd : d*r=12) (i : Fin (n+1)) :
    (d:ℤ)^n ∣ factor d i * (12:ℤ)^i.val := by
  have he : (d:ℤ)*r=12 := by exact_mod_cast hd
  unfold factor
  rw [←he,mul_pow,neg_pow,← mul_assoc, mul_right_comm _ (n.choose i.val:ℤ),
    mul_assoc ((-1:ℤ)^_),← pow_add,Nat.sub_add_cancel (show i.val ≤ n by omega)]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _

lemma reverse_coef (p : Terms n) :
    (12:ℤ)^(5*n) ∣ coef p * 12^(degree p) := by
  have h := mul_dvd_mul (mul_dvd_mul
    (scaled_factor 2 6 (by decide) p.1) (scaled_factor 3 4 (by decide) p.2.1))
    (scaled_factor 4 3 (by decide) p.2.2)
  have he : (12:ℤ)^(5*n) = 2^(4*n)*3^(5*n)*4^(3*n) := by
    rw [pow_mul,pow_mul (2:ℤ),pow_mul (3:ℤ),pow_mul (4:ℤ),←mul_pow,←mul_pow]
    norm_num
  rw [he,coef,degree,pow_add,pow_add]
  convert h using 1
  ring

end Bounds.Entropy.Logs
