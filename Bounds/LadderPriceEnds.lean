import Bounds.LadderPriceLog
import Bounds.LadderPriceEnclose

/-!
# Verifying rational strict bounds on the priced speed

The effective price and the response threshold both involve logarithms.
Each test uses only directed rational approximations. In particular
all comparisons performed by the checker are decidable.
-/

namespace Bounds.Price.Certificate
open Real Filter
open scoped Topology

structure Lower where
  c : ℚ
  B : ℕ
  H : ℕ
  D : ℕ
  j : ℕ

structure Upper where
  n : ℕ
  j : ℕ

def effective (r C d : ℚ) := r/(1+C*d)

def before (r C : ℚ) (w : Lower) : Bool :=
  let t := effective r C (long (1/2) w.j)
  decide (0<C ∧ C*long (1/3) w.j-1 < left t w.c w.B w.D w.H * (1+C*short (1/2) w.j))

def after (r C : ℚ) (w : Upper) : Bool :=
  let t := effective r C (short (1/2) w.j)
  decide (0<C ∧ upper t w.n * (1+C*long (1/2) w.j) < C*short (1/3) w.j-1)

variable {r C d : ℚ}

theorem nonneg (hr : 0 ≤ (r:ℝ)) (hC : 0 ≤ (C:ℝ)) (hd : 0 ≤ (d:ℝ)) :
    (0:ℝ) ≤ effective r C d := by
  unfold effective
  push_cast
  positivity

theorem long_pos (j : ℕ) : (0:ℝ) ≤ long (1/2) j :=
  (three.pos j).trans ((three.left j).trans (three.right j))

theorem lo3 (j : ℕ) : (short (1/2) j:ℝ) ≤ log 3 := by simpa using three.left j
theorem hi3 (j : ℕ) : log 3 ≤ (long (1/2) j:ℝ) := by simpa using three.right j
theorem lo2 (j : ℕ) : (short (1/3) j:ℝ) ≤ log 2 := by simpa using two.left j
theorem hi2 (j : ℕ) : log 2 ≤ (long (1/3) j:ℝ) := by simpa using two.right j

theorem before_sound {w : Lower} (hr : 0 ≤ (r:ℝ)) (h : before r C w = true) :
    (C:ℝ) < speed r := by
  let t := effective r C (long (1/2) w.j)
  obtain ⟨hc,hm⟩ := of_decide_eq_true (show decide (0<C ∧
    C*long (1/3) w.j-1 < left t w.c w.B w.D w.H*(1+C*short (1/2) w.j)) = true from h)
  have hC : 0 < (C:ℝ) := by exact_mod_cast hc
  have hm' : (C:ℝ)*long (1/3) w.j-1 <
      (left t w.c w.B w.D w.H:ℝ)*(1+(C:ℝ)*short (1/2) w.j) := by exact_mod_cast hm
  have ht := nonneg hr hC.le (long_pos w.j)
  have hq : (t:ℝ) ≤ r/(1+(C:ℝ)*log 3) := by
    unfold t effective
    push_cast
    exact div_le_div_of_nonneg_left hr (factor_pos hC.le)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hi3 _) hC.le))
  rw [lt_speed hr hC,div_lt_iff₀ (factor_pos hC.le)]
  have hz := three.pos w.j
  refine lt_of_le_of_lt (sub_le_sub_right (mul_le_mul_of_nonneg_left (hi2 w.j) hC.le) _)
    (hm'.trans_le ?_)
  apply (mul_le_mul_of_nonneg_right (left_le ht ..) (by positivity)).trans
  exact mul_le_mul (μ_mono _ ht _ hq) (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (lo3 _) hC.le)) (by positivity)
    (μ_nonneg _ (price_nonneg hr hC.le))

theorem after_sound {w : Upper} (hr : 0 ≤ (r:ℝ)) (h : after r C w = true) :
    speed r < (C:ℝ) := by
  let t := effective r C (short (1/2) w.j)
  obtain ⟨hc,hm⟩ := of_decide_eq_true (show decide (0<C ∧
    upper t w.n*(1+C*long (1/2) w.j) < C*short (1/3) w.j-1) = true from h)
  have hC : 0 < (C:ℝ) := by exact_mod_cast hc
  have hm' : (upper t w.n:ℝ)*(1+(C:ℝ)*long (1/2) w.j) <
      (C:ℝ)*short (1/3) w.j-1 := by exact_mod_cast hm
  have hz := three.pos w.j
  have ht := nonneg hr hC.le hz
  have hq : r/(1+(C:ℝ)*log 3) ≤ (t:ℝ) := by
    unfold t effective
    push_cast
    exact div_le_div_of_nonneg_left hr (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (lo3 _) hC.le))
  rw [speed_lt hr hC,lt_div_iff₀ (factor_pos hC.le)]
  refine lt_of_lt_of_le (lt_of_le_of_lt ?_ hm')
    (sub_le_sub_right (mul_le_mul_of_nonneg_left (lo2 _) hC.le) _)
  exact mul_le_mul ((μ_mono _ (price_nonneg hr hC.le) _ hq).trans (le_upper ht _))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hi3 _) hC.le))
    (factor_pos hC.le).le ((μ_nonneg _ ht).trans (le_upper ht _))

theorem effective_limit (hr : 0 ≤ (r:ℝ)) (hC : 0 ≤ (C:ℝ))
    {f : ℕ → ℚ} (hp : ∀ j, 0 ≤ (f j:ℝ))
    (h : Tendsto (fun n => (f n:ℝ)) atTop (𝓝 (log 3))) :
    Tendsto (fun n => μ (effective r C (f n))) atTop (𝓝 (μ (r/(1+(C:ℝ)*log 3)))) := by
  have he : Tendsto (fun n => (effective r C (f n):ℝ)) atTop (𝓝 (r/(1+(C:ℝ)*log 3))) := by
    unfold effective
    push_cast
    exact tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.mul h))
      (factor_pos hC).ne'
  exact (μ_cont _ (price_nonneg hr hC)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨he,Eventually.of_forall fun n => nonneg hr hC (hp n)⟩)

end Bounds.Price.Certificate
