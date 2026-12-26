import Bounds.CouplingBasic

/-! Split the common input after j bits and compare remaining counts. -/
noncomputable section
namespace Bounds.Coupling
open Density Real Finset

def joint (q : ℝ) (b a c x y s : ℕ) := avg b fun z =>
  max (q^(a+ups b (x+3^a*s*z))) (q^(c+ups b (y+3^c*s*z)))

def child (q : ℝ) (b j d x y s : ℕ) :=
  joint q b (d+ups j x) (ups j y) (after j x) (after j y) s

variable {q : ℝ} {b a c d i j x y s : ℕ}

theorem joint_symm (q : ℝ) (b a c x y s : ℕ) :
    joint q b a c x y s = joint q b c a y x s := by simp only [joint,max_comm]

theorem joint_pair (hq : 0 ≤ q) (he : a=d+c) :
    joint q b a c x y s = q^c * pair q b d x y (3^c*s) := by
  subst a
  rw [joint,pair,avg,avg,← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_max_of_nonneg _ _ (pow_nonneg hq _),← pow_add,← pow_add,
    pow_add 3,mul_assoc (3^d) (3^c) s,show d+c=c+d by omega,add_assoc c]

theorem pair_split (q : ℝ) (b j d x y s : ℕ) :
    pair q (j+b) d x y s =
      avg j (fun i => child q b j d (x+3^d*s*i) (y+s*i) s) := by
  rw [pair, avg_split]
  congr 1
  funext i
  unfold child joint
  congr 1
  funext z
  rw [mul_add, mul_add,← add_assoc,← add_assoc,
    mul_left_comm (3^d*s) (2^j),mul_left_comm s (2^j), ups_plus,ups_plus,
    ← add_assoc d,pow_add 3,mul_comm (3^d) (3^(ups j _)),mul_assoc (3^(ups j _)) (3^d) s,
    mul_assoc (3^(ups j _)) (3^d*s) z,mul_assoc (3^(ups j _)) s z]

theorem pair_succ (q : ℝ) (b d x y s : ℕ) :
    2*pair q (b+1) d x y s =
      joint q b (d+x%2) (y%2) (move x) (move y) s +
      joint q b (d+(x+3^d*s)%2) ((y+s)%2) (move (x+3^d*s)) (move (y+s)) s := by
  rw [Nat.add_comm b,pair_split]
  have h (x : ℕ) : ups 1 x = x%2 := by rw [ups_next,ups,add_zero]
  simp only [avg,pow_one,sum_range_succ,sum_range_zero,zero_add,mul_zero,add_zero,mul_one,
    child,h,after]
  ring

theorem joint_le (hq : 0 ≤ q) (hq' : q ≤ 1) (he : c ≤ a) :
    joint q b a c x y s ≤ pair q b (a-c) x y (3^c*s) := by
  rw [joint_pair hq (Nat.sub_add_cancel he).symm]
  apply mul_le_of_le_one_left _ (pow_le_one₀ hq hq')
  unfold pair avg
  exact div_nonneg (sum_nonneg (fun _ _ => le_max_of_le_left (by positivity))) (by positivity)

theorem pair_zero (hq : 0 ≤ q) (hu : q ≤ 1) (d x y s : ℕ) :
    pair q 0 d x y s = 1 := by
  simp [pair,ups,avg,max_eq_right (pow_le_one₀ hq hu : q^d ≤ 1)]

end Bounds.Coupling
