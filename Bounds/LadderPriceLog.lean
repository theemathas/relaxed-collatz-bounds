import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Bounds.PriceSpeed

/-! Converging rational intervals for the logarithms in the speed equations. -/

namespace Bounds.Price.Certificate
open Real Finset Filter
open scoped Topology

def short (x : ℚ) (n : ℕ) : ℚ :=
  2 * ∑ i ∈ range n, x^(2*i+1)/(2*i+1:ℚ)

def long (x : ℚ) (n : ℕ) : ℚ :=
  short x n + 2*x^(2*n+1)/(1-x^2)

structure LogBounds (x y : ℚ) : Prop where
  pos : ∀ n, (0:ℝ) ≤ short x n
  left : ∀ n, (short x n:ℝ) ≤ log y
  right : ∀ n, log y ≤ (long x n:ℝ)
  limLeft : Tendsto (fun n => (short x n:ℝ)) atTop (𝓝 (log y))
  limRight : Tendsto (fun n => (long x n:ℝ)) atTop (𝓝 (log y))

theorem log_bounds {x y : ℚ} (h₀ : 0 ≤ (x:ℝ)) (h : (x:ℝ) < 1)
    (he : (1+(x:ℝ))/(1-x) = y) : LogBounds x y := by
  have hlo (n : ℕ) : (short x n:ℝ) ≤ log y := by
    have hs := sum_range_le_log_div h₀ h n
    rw [he] at hs
    unfold short
    push_cast
    linarith only [hs]
  have hhi (n : ℕ) : log y ≤ (long x n:ℝ) := by
    have hs := log_div_le_sum_range_add h₀ h n
    rw [he] at hs
    unfold long short
    push_cast
    rw [mul_div_assoc]
    linarith only [hs]
  have herr (n : ℕ) :
      (long x n:ℝ) = short x n + (2:ℝ)*x^(2*n+1)/(1-(x:ℝ)^2) := by
    unfold long
    push_cast
    rfl
  have hz : Tendsto (fun n : ℕ => (2:ℝ)*x^(2*n+1)/(1-(x:ℝ)^2)) atTop (𝓝 0) := by
    have hp : (x:ℝ)^2 < 1 := by nlinarith
    simp only [pow_succ _ (2*_),pow_mul]
    simpa using ((tendsto_const_nhds (x:=(2:ℝ))).mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hp).mul_const (x:ℝ))).div_const
        (1-(x:ℝ)^2)
  have hlim : Tendsto (fun n => (short x n:ℝ)) atTop (𝓝 (log y)) := by
    have hbelow : Tendsto (fun n : ℕ => log y - (2:ℝ)*x^(2*n+1)/(1-(x:ℝ)^2))
        atTop (𝓝 (log y)) := by
      simpa using (tendsto_const_nhds (x:=log y)).sub hz
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hbelow tendsto_const_nhds ?_ hlo
    intro n
    dsimp only
    linarith only [hhi n,herr n]
  refine ⟨?_,hlo,hhi,hlim,?_⟩
  · intro n
    unfold short
    push_cast
    positivity
  simp_rw [herr]
  simpa using hlim.add hz

theorem two : LogBounds (1/3) 2 := log_bounds (by norm_num) (by norm_num) (by norm_num)

theorem three : LogBounds (1/2) 3 := log_bounds (by norm_num) (by norm_num) (by norm_num)

theorem fourThirds : LogBounds (1/7) (4/3) :=
  log_bounds (by norm_num) (by norm_num) (by norm_num)

end Bounds.Price.Certificate
