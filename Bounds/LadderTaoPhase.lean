import Bounds.LadderSpreadPhase
import Bounds.LadderTaoFrame

/-! Ternary additive characters and the loss on a mixed pair. -/

noncomputable section
namespace Bounds.Tao
open Spread

def χ (r : ℕ) (k : ℤ) : ℂ := phase ((k:ℚ)/3^r)

variable {r : ℕ} {k a b : ℤ}

@[simp] theorem norm_χ (r : ℕ) (k : ℤ) : ‖χ r k‖ = 1 := norm_phase _

theorem χ_add (r : ℕ) (k a : ℤ) : χ r (k+a) = χ r k * χ r a := by
  rw [χ,χ,χ,Int.cast_add,add_div,phase_add]

theorem χ_three (r : ℕ) (k : ℤ) : χ (r+1) (3*k) = χ r k := by
  unfold χ
  congr 1
  rw [pow_succ]
  push_cast
  field_simp

theorem χ_eq (h : a ≡ b [ZMOD 3^r]) : χ r a = χ r b := by
  obtain ⟨q,rfl⟩ := Int.modEq_iff_add_fac.mp h
  rw [χ_add]
  have he : χ r (3^r*q) = 1 := by
    rw [χ,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_div_cancel_left₀ _ (by positivity),
      phase_int]
  rw [he,mul_one]

private theorem distance (ha : 4*a ≡ k [ZMOD 3^r]) (hu : ¬ Muted r k) :
    1/8 ≤ ‖χ r a - 1‖ := by
  let x : ℚ := (a:ℚ)/3^r
  let m := round x
  have hd : ¬ 32*|a-3^r*m| ≤ (3:ℤ)^r := by
    intro h
    exact hu ⟨a-3^r*m,((Int.sub_modulus_mul_modEq_iff.mpr
      (Int.ModEq.refl a)).mul_left 4).trans ha,h⟩
  have he : (1:ℚ) ≤ 32*|x-(m:ℚ)| := by
    unfold x
    rw [div_sub' (by positivity),abs_div,abs_of_pos (by positivity : (0:ℚ)<3^r),
      ←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (lt_of_not_ge hd).le
  have hl := phase_lower x
  have hb : (1:ℝ) ≤ 32*((|x-(m:ℚ)|:ℚ):ℝ) := by exact_mod_cast he
  change 1/8 ≤ ‖phase x-1‖
  unfold m at hb
  push_cast at hb hl
  linarith only [hb,hl]

theorem mixed (ha : 4*a ≡ k [ZMOD 3^r]) :
    ‖χ r a+1‖ ≤ 2*charge r k := by
  rw [charge]
  split
  · exact (norm_add_le ..).trans (by simp; norm_num)
  next h =>
    have he : ‖χ r a+1‖^2 + ‖χ r a-1‖^2 = 4 := by
      rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub,
        Complex.normSq_eq_norm_sq,norm_χ,Complex.normSq_one]
      ring
    have hh := pow_le_pow_left₀ (by norm_num) (distance ha h) 2
    unfold atten
    by_contra! ht
    linarith only [he,hh,pow_le_pow_left₀ (by norm_num) ht.le 2]

end Bounds.Tao
