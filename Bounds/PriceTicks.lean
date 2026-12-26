import Bounds.LadderPriceRecord

/-! The changes in the tilted score control the changes in the number
of ups independently of the number of exceptions. -/

noncomputable section
namespace Bounds.Price

variable {t c : ℝ} {C a b e f n : ℕ}

theorem ticks_rise (ht : 0 ≤ t) (hc : 2 ≤ c) (ha : a ≤ b) (he : e ≤ f) :
    ticks t c a e + 2*(b-a) ≤ ticks t c b f := by
  have h : c*((a:ℝ)+t*e) + ((2*(b-a):ℕ):ℝ) ≤ c*((b:ℝ)+t*f) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub ha]
    have hi : (a:ℝ) ≤ b := by exact_mod_cast ha
    have hj : (e:ℝ) ≤ f := by exact_mod_cast he
    linarith only [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hi),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj ht) (by linarith : 0 ≤ c)]
  have h' := Nat.ceil_mono h
  have : 0 ≤ c := by linarith
  rw [Nat.ceil_add_natCast (by positivity)] at h'
  exact h'

theorem ticks_mono (ht : 0 ≤ t) (hc : 2 ≤ c) (ha : a ≤ b) (he : e ≤ f) :
    ticks t c a e ≤ ticks t c b f :=
  (Nat.le_add_right ..).trans (ticks_rise ht hc ha he)

theorem ticks_min (ht : 0 ≤ t) (hc : 2 ≤ c) (a e : ℕ) :
    2*a ≤ ticks t c a e := by
  have := ticks_rise ht hc (Nat.zero_le a) (Nat.zero_le e)
  omega

theorem ticks_extra (ht : 0 ≤ t) (hc : 2 ≤ c) (hC : 2*c*(1+t) ≤ C)
    (ha : b ≤ a+n) (he : f ≤ e+n) :
    ticks t c b f ≤ ticks t c a e + C*n := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_add,Nat.cast_mul]
  have hi : (b:ℝ) ≤ a+n := by exact_mod_cast ha
  have hj : (f:ℝ) ≤ e+n := by exact_mod_cast he
  have hn : c*(1+t) ≤ C := by nlinarith
  have hc' : 0 ≤ c := by linarith
  unfold ticks
  linarith only [mul_le_mul_of_nonneg_left hi hc',
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj ht) hc',
    mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg n),Nat.le_ceil (c*((a:ℝ)+t*e))]

end Bounds.Price
