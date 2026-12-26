import Bounds.LadderTaoHigh
import Bounds.LadderTaoEnergy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A Fourier comparison on a sum of independent offsets

For a test of modulus one, control its change under a translation.
The transform of the test and the prefix are handled in square mean.
Only the suffix needs a uniform estimate.
-/

noncomputable section
namespace Bounds.Tao
open Finset
open scoped Classical

variable {A r R j d b m : ℕ} {C P : ℝ} {δ : ℤ} {f : ℤ → ℂ}
  {α γ : Type} {s : Finset α} {t : Finset γ} {u : α → ℤ} {v : γ → ℤ}

theorem convolution (hp : Periodic R f) (s : Finset α) (t : Finset γ)
    (u : α → ℤ) (v : γ → ℤ) (δ : ℤ) :
    (3:ℂ)^R * (∑ x ∈ s, ∑ y ∈ t, (f (u x+v y+δ) - f (u x+v y))) =
      ∑ k ∈ range (modn R), transform R f k * wave s u (fun _ => 1) R k *
        ((χ R (k*δ)-1) * ∑ y ∈ t, χ R (k*v y)) := by
  conv_lhs =>
    simp only [mul_sum,mul_sub,←inversion hp,←sum_sub_distrib]
  simp_rw [show ∀ x : α, (∑ y ∈ t, ∑ k ∈ range (modn R),
       (transform R f k * χ R (k*(u x+v y+δ)) -
        transform R f k * χ R (k*(u x+v y)))) =
     ∑ k ∈ range (modn R), ∑ y ∈ t,
       (transform R f k * χ R (k*(u x+v y+δ)) -
        transform R f k * χ R (k*(u x+v y))) from fun x => sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [wave,one_mul,mul_add,χ_add]
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun y _ => by ring

theorem osc (hp : Periodic R f) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hs : ∑ k ∈ range (modn R), ‖wave s u (fun _ => 1) R k‖^2 ≤ P^2)
    (ht : ∀ k : ℕ, ‖(χ R (k*δ)-1) * ∑ y ∈ t, χ R (k*v y)‖ ≤ C)
    (hP : 0 ≤ P) (hC : 0 ≤ C) :
    ‖∑ x ∈ s, ∑ y ∈ t, (f (u x+v y+δ) - f (u x+v y))‖ ≤ P*C := by
  let H (k : ℕ) := ‖transform R f k‖
  let J (k : ℕ) := ‖wave s u (fun _ => 1) R k‖
  have hm : (∑ k ∈ range (modn R), H k * J k) ≤ ((3:ℝ)^R)*P := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    apply (sum_mul_sq_le_sq_mul_sq ..).trans
    exact mul_le_mul (transform_energy hf R) hs
      (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 3^R by positivity)
  rw [show (3:ℝ)^R = ‖(3:ℂ)^R‖ by simp,←norm_mul,convolution hp,norm_pow,
    Complex.norm_ofNat,←mul_assoc]
  apply (norm_sum_le ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hm hC)
  rw [sum_mul]
  apply sum_le_sum
  intro k _
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (ht k) (by positivity)

theorem χ_drop (j r : ℕ) (a : ℤ) : χ (j+r) (3^j*a) = χ r a := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_add,pow_succ',mul_assoc,χ_three,ih]

theorem suffix (h : Raw A C) (hc : 0 ≤ C) (hR : R=j+r) (hR' : R=m+d)
    (hd : d < r) (hδ : 3^m ∣ δ) (b k : ℕ) :
    ‖(χ R (k*δ)-1) * ∑ y ∈ words b r, χ R (k*(3^j*value y))‖ ≤
      2*C*2^b / ((r:ℝ)-d)^A := by
  have hpos : 0 < (r:ℝ)-d := sub_pos.mpr (Nat.cast_lt.mpr hd)
  by_cases hk : (3:ℤ)^d ∣ k
  · have h₁ : (3:ℤ)^R ∣ k*δ := by
      rw [hR',pow_add,mul_comm]
      exact mul_dvd_mul hk hδ
    rw [χ_iff.mpr h₁,sub_self,zero_mul,norm_zero]
    positivity
  have hh : ‖χ R (k*δ)-1‖ ≤ 2 := (norm_sub_le ..).trans (by simp;norm_num)
  rw [norm_mul,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    (by positivity : 0 ≤ ((r:ℝ)-d)^A)).trans
  rw [hR]
  simp_rw [mul_left_comm (k:ℤ) ((3:ℤ)^j),χ_drop]
  linarith only [h b r d k hd.le hk]

end Bounds.Tao
