import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A finite Fourier estimate for rational points

No limiting or integration argument is used. A phase whose argument
stays at distance at least 1/D from every integer has geometric sums
of magnitude at most D/2.
-/

namespace Bounds.Spread
open Finset

noncomputable def phase (x : ℚ) : ℂ :=
  Complex.exp (Complex.I * ((2*Real.pi*(x:ℝ):ℝ):ℂ))

theorem phase_add (x y : ℚ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [Rat.cast_add,mul_add,Complex.ofReal_add,mul_add,Complex.exp_add]

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_int (m : ℤ) : phase m = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I m using 2
  push_cast
  ring

theorem phase_sub_int (x : ℚ) (m : ℤ) : phase (x-m) = phase x := by
  rw [sub_eq_add_neg,← Int.cast_neg,phase_add,phase_int,mul_one]

theorem phase_nat_mul (k : ℕ) (x : ℚ) : phase (k*x) = phase x ^ k := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem phase_conj (x : ℚ) : (starRingEnd ℂ) (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  congr 1
  ring

@[simp] theorem norm_phase (x : ℚ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem phase_lower (x : ℚ) :
    4 * (|x - (round x:ℚ)|:ℝ) ≤ ‖phase x - 1‖ := by
  rw [← phase_sub_int x (round x),phase,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  let t : ℝ := ((x - (round x:ℚ) : ℚ):ℝ)
  have ht : |t| ≤ 1/2 := by
    unfold t
    rw [← Rat.cast_abs]
    have ht := (Rat.cast_le (K:=ℝ)).mpr (abs_sub_round x)
    push_cast at ht
    push_cast
    exact ht
  have hp := Real.pi_pos
  have hs : |Real.pi*t| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos hp,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left ht hp.le
  have h := Real.mul_abs_le_abs_sin hs
  rw [abs_mul,abs_of_pos hp,← mul_assoc,div_mul_cancel₀ _ hp.ne'] at h
  rw [show 2*Real.pi*t/2=Real.pi*t by ring]
  unfold t at h ⊢
  push_cast at h ⊢
  linarith

noncomputable def wave (M : ℕ) (x : ℚ) : ℂ :=
  ∑ j ∈ range M, phase (j*x)

theorem wave_norm (M : ℕ) (x : ℚ) : ‖wave M x‖ ≤ M := by
  unfold wave
  refine (norm_sum_le _ _).trans ?_
  simp

theorem wave_close {D : ℕ} {x : ℚ}
    (hx : ∀ z : ℤ, 1 ≤ (D:ℚ)*|x-z|) (M : ℕ) :
    2*‖wave M x‖ ≤ D := by
  have hd : (1:ℝ) ≤ D*|((x:ℝ) - (round x:ℝ))| := by
    exact_mod_cast hx (round x)
  have hc := phase_lower x
  push_cast at hc
  have he : wave M x * (phase x - 1) = phase x ^ M - 1 := by
    simp only [wave,phase_nat_mul,geom_sum_mul]
  have ha : ‖wave M x‖ * ‖phase x - 1‖ ≤ 2 := by
    rw [← norm_mul,he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,norm_phase,one_pow,norm_one]
    norm_num
  have h₁ := mul_le_mul_of_nonneg_left hd (norm_nonneg (wave M x))
  have h₂ := mul_le_mul_of_nonneg_left hc
    (show 0 ≤ (D:ℝ)*‖wave M x‖ by positivity)
  have h₃ := mul_le_mul_of_nonneg_left ha (show 0 ≤ (D:ℝ) by positivity)
  linarith

end Bounds.Spread
