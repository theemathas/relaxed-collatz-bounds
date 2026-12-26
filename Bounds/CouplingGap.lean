import Bounds.CouplingBasic

/-! Normalize displacement by the slope gap, then use its square root.
The two parity cases have total multiplier strictly less than two. -/
noncomputable section
namespace Bounds.Coupling
open Density Real

variable {x y i j a b d e : ℕ}

theorem gap_move (h : d+x%2 = e+y%2) :
    gap e (move x) (move y) =
      3^(y%2)/2*gap d x y + (((x%2:ℕ):ℝ)/3^e-((y%2:ℕ):ℝ))/2 := by
  have he : (3:ℝ)^(x%2)/3^e = 3^(y%2)/3^d := by
    rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,← pow_add]
    congr 1
    omega
  have hh (z : ℕ) : (move z:ℝ) = (3^(z%2)*(z:ℝ)+((z%2:ℕ):ℝ))/2 := by
    rw [eq_div_iff (by norm_num),mul_comm]
    exact_mod_cast move_eq z
  rw [gap,gap,hh,hh]
  have he' := congrArg (· * (x:ℝ)) he
  field_simp at he' ⊢
  linarith

theorem amp_move (h : d+x%2 = e+y%2) {v : ℝ} (hv : 0 ≤ v)
    (hv' : (3:ℝ)^(y%2)/2 ≤ v^2) :
    amp e (move x) (move y) ≤ v*amp d x y + 1 := by
  have hx : (0:ℝ) ≤ ((x%2:ℕ):ℝ)/3^e := by positivity
  have hx' : ((x%2:ℕ):ℝ)/3^e ≤ 1 :=
    (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans
      (by exact_mod_cast show x%2 ≤ 1 by omega)
  have hy : ((y%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast show y%2 ≤ 1 by omega
  have hg : |(((x%2:ℕ):ℝ)/3^e-((y%2:ℕ):ℝ))/2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (y%2)]
  unfold amp
  rw [gap_move h, sqrt_le_iff]
  refine ⟨by positivity, (abs_add_le _ _).trans ?_⟩
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 3^(y%2)/2)]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right hv' (abs_nonneg _)) hg)
  rw [add_sq,mul_pow,Real.sq_sqrt (abs_nonneg _)]
  linarith [show 0 ≤ v * √|gap d x y| by positivity]

theorem amp_even (hy : y%2=0) (h : d+x%2 = e) :
    amp e (move x) (move y) ≤ 0.71*amp d x y + 1 :=
  amp_move (by omega) (by norm_num) (by rw [hy]; norm_num)

theorem amp_odd (hy : y%2=1) (h : d+x%2 = e+1) :
    amp e (move x) (move y) ≤ 1.23*amp d x y + 1 :=
  amp_move (by omega) (by norm_num) (by rw [hy]; norm_num)

end Bounds.Coupling
