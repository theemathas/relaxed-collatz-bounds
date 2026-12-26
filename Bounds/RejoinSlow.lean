import Bounds.DensityMean
import Bounds.DensityParity

/-! Uniform upper tail after a best prefix. -/
noncomputable section
namespace Bounds.Rejoin
open Density Finset Real Filter
open scoped Classical

private theorem high (n y a : ℕ) :
    mass (2^n) (fun x => 5*n < 9*ups n (y+3^a*x)) ≤
      (2:ℝ)^n * exp (-(n:ℝ)/162) := by
  have ho : 3^a%2 ≠ 0 :=
    (Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)).trans_ne (by decide)
  apply le_of_mul_le_mul_right _ (exp_pos ((n:ℝ)/81))
  apply (mass_tilt (fun x => mgf (1/9) n (y+3^a*x)) (fun _ => (exp_pos _).le) ?_).trans
  · rw [sum_mgf n _ _ ho, mul_pow, mul_assoc, ← exp_add,
       show -(n:ℝ)/162 + n/81 = n*((1/9)^2/2) by ring, exp_nat_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) _) (by positivity)
  intro x _ hx
  unfold mgf
  rw [exp_le_exp]
  have hh : 5*(n:ℝ) < 9*(ups n (y+3^a*x):ℝ) := by exact_mod_cast hx
  linarith

private theorem slow_one (i d m n : ℕ) (hn : n ≤ m) (hp : 4*(m:ℝ) ≤ exp ((n:ℝ)/162)) :
    mass (2^m) (fun x => 5*n < 9*(best (i+n) (d+2^i*x)-best i d)) * m ≤
      (2:ℝ)^m/2 := by
  obtain ⟨y,h⟩ := best_run i d
  have hb (A : ℕ) :
      mass (2^n) (fun x => 5*n < 9*(best (i+n) (d+2^i*(A+x))-best i d)) ≤
        (↑(2^n:ℕ):ℝ)*exp (-(n:ℝ)/162) := by
    push_cast
    apply le_trans _ (high n (y+3^(best i d)*A) (best i d))
    refine mass_mono le_rfl fun x _ hx => ?_
    obtain ⟨_,p⟩ := ups_trace n (y+3^(best i d)*(A+x))
    have hh := best_le ((runs_plus h (A+x)).append p.runs)
    rw [mul_add (3^_),←add_assoc y] at hh
    omega
  apply le_trans (mul_le_mul_of_nonneg_right (mass_complete (m:=2^n)
    (P:=fun x => 5*n < 9*(best (i+n) (d+2^i*x)-best i d))
    (by positivity) (exp_pos _).le hb) (by positivity))
  push_cast
  rw [neg_div,exp_neg]
  have hle : (2:ℝ)^n ≤ 2^m := pow_le_pow_right₀ (by norm_num) hn
  rw [←div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ (exp_pos _)]
  nlinarith only [mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (2:ℝ)^m)]

theorem slow (Q : ℕ) (hQ : 1 ≤ Q) : ∀ᶠ m : ℕ in atTop, ∀ i d : ℕ, d < 2^i →
    (mass (2^m) (fun x => 5 * (m/Q) < 9 * (best (i+m/Q) (d+2^i*x) - best i d)) +
      mass (2^m) (fun x => 5*m < 9*(best (i+m) (d+2^i*x) - best i d))) * m ≤
      (2:ℝ)^m := by
  filter_upwards [eventually_ge_atTop (Q*(1000000*Q))] with m hm
  intro i d _
  have hn : 1000000*Q ≤ m/Q := by
    apply (Nat.le_div_iff_mul_le hQ).mpr
    rwa [mul_comm]
  have hj : m < Q*(m/Q+1) := Nat.lt_mul_div_succ m hQ
  have hc : 4*(m:ℝ) ≤ exp ((↑(m/Q:ℕ):ℝ)/162) := by
    let w := (↑(m/Q:ℕ):ℝ)
    have hn' : 1000000*(Q:ℝ) ≤ w := by unfold w; exact_mod_cast hn
    have hj' : (m:ℝ) < Q*(w+1) := by unfold w; exact_mod_cast hj
    have hq' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
    have h1 : 4*(m:ℝ) ≤ w/324*(w/324) := by
      nlinarith only [hj', mul_le_mul_of_nonneg_right hn' (by unfold w; positivity : 0 ≤ w),
        mul_le_mul_of_nonneg_right (show 1 ≤ w by linarith) (Nat.cast_nonneg (α:=ℝ) Q)]
    apply h1.trans
    rw [show (↑(m/Q:ℕ):ℝ)/162 = w/324 + w/324 by unfold w; ring,exp_add]
    have hh : w/324 ≤ exp (w/324) := by linarith [add_one_le_exp (w/324)]
    exact mul_self_le_mul_self (by unfold w; positivity) hh
  have hle : m/Q ≤ m := Nat.div_le_self ..
  rw [add_mul]
  have hb := slow_one i d m _ hle hc
  have ha := slow_one i d m m le_rfl
    (hc.trans (exp_le_exp.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by norm_num))))
  exact (add_le_add hb ha).trans_eq (add_halves _)

#print axioms slow
end Bounds.Rejoin
