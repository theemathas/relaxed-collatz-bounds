import Bounds.RidoutGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Parameters and archimedean bounds for a violation of a two-base
separation inequality at one scale. -/

noncomputable section
namespace Bounds.Ridout
open Real Filter
open scoped Classical

structure Point (r s C M : ℕ) where
  X : ℕ
  Y : ℕ
  a : ℕ
  b : ℕ
  hx : 0 < X
  hy : 0 < Y
  hn : X ≠ Y
  ha : r^a ∣ X
  hb : s^b ∣ Y
  x_size : log X ≤ C*(M:ℝ)
  y_size : log Y ≤ C*(M:ℝ)
  close : exp M * X * |(X:ℝ)-Y| ≤ (r:ℝ)^a*s^b

variable {r s C M : ℕ}

theorem point (h : ¬Gap r s C M) : Nonempty (Point r s C M) := by
  unfold Gap at h
  push Not at h
  obtain ⟨X,Y,a,b,hx,hy,hn,ha,hb,h₀,h₁,h₂⟩ := h
  exact ⟨⟨X,Y,a,b,hx,hy,hn,ha,hb,h₀,h₁,h₂⟩⟩

namespace Point
variable (p : Point r s C M)

def A := (p.a:ℝ) * log r
def B := (p.b:ℝ) * log s
def loss := 2*log p.X - p.A - p.B + (M:ℝ)
def x := (p.Y:ℚ)/p.X

theorem hX : (0:ℝ) < p.X := Nat.cast_pos.mpr p.hx
theorem hY : (0:ℝ) < p.Y := Nat.cast_pos.mpr p.hy
theorem valA (hr : 0 < r) : exp p.A = (r:ℝ)^p.a := by
  rw [A,exp_nat_mul,exp_log (by positivity)]
theorem valB (hs : 0 < s) : exp p.B = (s:ℝ)^p.b := by
  rw [B,exp_nat_mul,exp_log (by positivity)]

theorem a_small (hr : 0 < r) : p.A ≤ log p.X := by
  rw [←exp_le_exp,p.valA hr,exp_log p.hX]
  exact_mod_cast Nat.le_of_dvd p.hx p.ha
theorem b_small (hs : 0 < s) : p.B ≤ log p.Y := by
  rw [←exp_le_exp,p.valB hs,exp_log p.hY]
  exact_mod_cast Nat.le_of_dvd p.hy p.hb

theorem size : exp M * |(p.X:ℝ)-p.Y| ≤ p.Y := by
  apply le_of_mul_le_mul_left _ p.hX
  rw [mul_left_comm,←mul_assoc]
  exact p.close.trans (mul_le_mul (by exact_mod_cast Nat.le_of_dvd p.hx p.ha)
    (by exact_mod_cast Nat.le_of_dvd p.hy p.hb) (by positivity) p.hX.le)

theorem y_le (hm : 1 ≤ M) : (p.Y:ℝ) ≤ 2*p.X := by
  have he : 2 ≤ exp M := by
    have h : (1:ℝ) ≤ M := by exact_mod_cast hm
    linarith [add_one_le_exp (M:ℝ)]
  have h := (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans p.size
  linarith [neg_le_abs ((p.X:ℝ)-p.Y)]

theorem bounds (hr : 0 < r) (hs : 0 < s) (hm : 1 ≤ M) :
    (0 ≤ p.A ∧ p.A ≤ (2*C+1:ℝ)*M) ∧
    (0 ≤ p.B ∧ p.B ≤ (2*C+1:ℝ)*M) ∧
    ((M:ℝ)-1 ≤ p.loss ∧ p.loss ≤ (2*C+1:ℝ)*M) := by
  have ha : 0 ≤ p.A := mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  have hb : 0 ≤ p.B := mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  have hy := log_le_log p.hY (p.y_le hm)
  rw [log_mul (by norm_num) p.hX.ne'] at hy
  have h₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hz := Nat.cast_nonneg (α:=ℝ) M
  have hx := p.x_size
  have hy' := p.y_size
  have h := p.a_small hr
  have h' := p.b_small hs
  have hc := mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) hz
  unfold loss
  exact ⟨⟨ha,by linarith⟩,⟨hb,by linarith⟩,by constructor <;> linarith⟩

theorem error (hr : 0 < r) (hs : 0 < s) :
    |(p.x:ℝ)-1| ≤ exp (-p.loss) := by
  have hx := p.hX
  rw [x,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,div_sub_one hx.ne',abs_div,
    abs_of_pos hx,abs_sub_comm,loss,
    show -(2*log p.X - p.A - p.B + (M:ℝ)) = p.A + p.B - ((M:ℝ)+2*log p.X) by ring,
    exp_sub,exp_add,p.valA hr,p.valB hs,exp_add,two_mul,exp_add,exp_log hx]
  rw [div_le_div_iff₀ hx (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right p.close hx.le]

theorem avoid_one (hr : 0 < r) (hs : 0 < s) (C : ℕ) (z : ℚ) :
    ∀ᶠ m : ℕ in atTop, ∀ q : Point r s C m, q.x ≠ z := by
  by_cases hz : z = 1
  · refine Eventually.of_forall fun m q h => q.hn ?_
    have h' : (q.Y:ℚ)/q.X = 1 := h.trans hz
    have := (div_eq_one_iff_eq (by exact_mod_cast q.hx.ne' : (q.X:ℚ) ≠ 0)).mp h'
    exact_mod_cast this.symm
  have hp : 0 < |(z:ℝ)-1| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hz))
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1-log |(z:ℝ)-1|))]
    with m hm h q he
  have he' := q.error hr hs
  rw [he,← log_le_iff_le_exp hp] at he'
  change 1-log |(z:ℝ)-1| < (m:ℝ) at h
  linarith only [h,he',(q.bounds hr hs hm).2.2.1]

theorem avoid (hr : 0 < r) (hs : 0 < s) (C : ℕ) (S : Finset ℚ) :
    ∀ᶠ m : ℕ in atTop, ∀ q : Point r s C m, q.x ∉ S := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert z S _ ih =>
    filter_upwards [ih,avoid_one hr hs C z] with m h h' q
    exact fun he => (Finset.mem_insert.mp he).elim (h' q) (h q)

end Point
end Bounds.Ridout
