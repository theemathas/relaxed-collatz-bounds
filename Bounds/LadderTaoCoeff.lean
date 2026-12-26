import Bounds.LadderTaoPhase
import Bounds.LadderTaoWord

/-!
# Fourier coefficients of the Syracuse offset at a prescribed total

A word has weight 2^(-b), and its offset is value(w)/2^b. The
integer i2 r represents one half modulo 3^r.
-/

noncomputable section
namespace Bounds.Tao
open Finset

def i2 (r : ℕ) : ℤ :=
  Classical.choose (Int.mod_coprime ((show Nat.Coprime 2 3 by decide).pow_right r))

theorem i2_inv (r : ℕ) : i2 r * 2 ≡ 1 [ZMOD 3^r] := by
  have h := Classical.choose_spec
    (Int.mod_coprime ((show Nat.Coprime 2 3 by decide).pow_right r))
  simpa [i2,mul_comm] using h

variable {r b t : ℕ} {k a : ℤ}

theorem clear_two {c : ℤ} (h : (2:ℤ)^b*a ≡ 2^b*c [ZMOD 3^r]) :
    a ≡ c [ZMOD 3^r] := by
  have ht := h.mul_left ((i2 r)^b)
  rw [←mul_assoc,←mul_assoc,←mul_pow] at ht
  have hp := (i2_inv r).pow b
  simpa using ((hp.mul_right a).symm.trans ht).trans (hp.mul_right c)

theorem i2_eq (h : t ≤ r) : i2 r ≡ i2 t [ZMOD 3^t] := by
  have hx := (i2_inv r).of_dvd (pow_dvd_pow (3:ℤ) h)
  exact clear_two (b:=1) (by simpa [mul_comm] using hx.trans (i2_inv t).symm)

theorem i2_norm (r b : ℕ) : 2^b * (i2 r)^b ≡ 1 [ZMOD 3^r] := by
  simpa only [mul_pow,mul_comm,one_pow] using (i2_inv r).pow b

def coeff (b r : ℕ) (k : ℤ) : ℂ :=
  (∑ w ∈ words b r, χ r ((i2 r)^b*k*value w))/2^b

theorem coeff_eq (b : ℕ) (h : a ≡ k [ZMOD 3^r]) : coeff b r a = coeff b r k := by
  unfold coeff
  congr 1
  exact sum_congr rfl fun w _ => χ_eq ((h.mul_left _).mul_right _)

@[simp] theorem coeff_zero (k : ℤ) : coeff 0 0 k = 1 := by
  simp [coeff,value,χ,Spread.phase_zero]

@[simp] theorem coeff_left (r : ℕ) (k : ℤ) : coeff 0 (r+1) k = 0 := by simp [coeff]
@[simp] theorem coeff_right (b : ℕ) (k : ℤ) : coeff (b+1) 0 k = 0 := by simp [coeff]

theorem hit (b r : ℕ) (a : ℤ) (w : Word) :
    χ (r+1) (i2 (r+1)^b*a*(2^b+3*value w)) =
      χ (r+1) a * χ r (i2 r^b*a*value w) := by
  have h₁ : i2 (r+1)^b*a*2^b ≡ a [ZMOD 3^(r+1)] := by
    rw [show i2 (r+1)^b*a*2^b=2^b*i2 (r+1)^b*a by ring]
    simpa using (i2_norm (r+1) b).mul_right a
  rw [mul_add,χ_add,χ_eq h₁,
    show i2 (r+1)^b*a*(3*value w) = 3*(i2 (r+1)^b*a*value w) by ring,χ_three]
  congr 1
  exact χ_eq ((((i2_eq (Nat.le_succ r)).pow b).mul_right _).mul_right _)

theorem coeff_step (b : ℕ) (h : 2*a ≡ k [ZMOD 3^(r+1)]) :
    coeff (b+1) (r+1) k =
       (coeff b (r+1) a + χ (r+1) a * coeff b r a)/2 := by
  have ht : i2 (r+1)^(b+1)*k ≡ i2 (r+1)^b*a [ZMOD 3^(r+1)] := by
    have hh := h.symm.mul_left (i2 (r+1))
    rw [←mul_assoc] at hh
    rw [pow_succ (i2 (r+1)) b,mul_assoc]
    exact (show i2 (r+1)*k ≡ a [ZMOD 3^(r+1)] by
      simpa using hh.trans ((i2_inv _).mul_right a)).mul_left _
  unfold coeff
  rw [sum_congr rfl (fun w _ => χ_eq (ht.mul_right (value w))),
    words_succ,sum_union (disjoint_succ ..),sum_image (inj_succ ..),
    ←mul_div_assoc,mul_sum]
  have hh (w) (hw : w ∈ words b r) :
      χ (r+1) (i2 (r+1)^b*a*value (insert b w)) =
      χ (r+1) a * χ r (i2 r^b*a*value w) := by
    rw [value_succ (mem_words.mp hw).1]
    push_cast
    exact hit b r a w
  rw [sum_congr rfl hh,pow_succ]
  ring

end Bounds.Tao
