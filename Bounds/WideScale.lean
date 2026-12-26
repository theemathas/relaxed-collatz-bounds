import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Quantify the test lengths where polynomials in the binary
precision can be absorbed. -/
noncomputable section
namespace Bounds.Wide
open Real Filter

theorem slack (J W : ℕ) (hw : 2 ≤ W) {c : ℝ} (hc : 0<c) (v : ℝ) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ M : ℕ in atTop, ∀ z : ℕ, D*log M ≤ z →
      z/W < z ∧ z ≤ (2*W)*(z/W) ∧ v ≤ (↑(z/W:ℕ):ℝ) ∧ J*M ≤ 2^(z/W) ∧
      40*((↑(J*M:ℕ):ℝ)+1)^3 ≤ exp (c*↑(z/W:ℕ)) := by
  have hw' : 0<W := by omega
  have hp := log_pos (by norm_num : (1:ℝ)<2)
  let k := min c (log 2)
  have hk : 0 < k := lt_min hc hp
  let D := 16*W/k
  have hd : 0 < D := by unfold D; positivity
  have grow := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨D,hd,?_⟩
  filter_upwards [eventually_ge_atTop (J+1),eventually_ge_atTop 40,
    (grow.const_mul_atTop hd).eventually (eventually_ge_atTop (W:ℝ)),
    (grow.const_mul_atTop (show 0 < 8/k by positivity)).eventually
      (eventually_ge_atTop v)] with M hm hm' h₀ h₁
  intro z hz
  let h := z/W
  have hwz : W ≤ z := by exact_mod_cast h₀.trans hz
  have h₂ : 1 ≤ h := (Nat.le_div_iff_mul_le hw').mpr (by simpa using hwz)
  have h₃ : z ≤ (2*W)*h := by
    have h₄ : z < (h+1)*W := (Nat.div_lt_iff_lt_mul hw').mp (Nat.lt_succ_self h)
    exact h₄.le.trans ((Nat.mul_le_mul_right _ (show h+1 ≤ 2*h by omega)).trans_eq
      (by ring))
  have h₄ : 8/k*log M ≤ h := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(W:ℝ) by positivity)
    rw [← mul_assoc,show (2:ℝ)*W*(8/k) = D by unfold D; ring]
    exact hz.trans (by exact_mod_cast h₃)
  have h₅ : 8*log M ≤ k*h := by
    field_simp at h₄
    linarith only [h₄]
  refine ⟨Nat.div_lt_self (by omega) hw,h₃,h₁.trans h₄,?_,?_⟩
  · have h₆ : (J:ℝ)*M ≤ exp (log 2*h) := by
      apply le_trans (b:=exp (2*log M))
      · rw [two_mul,exp_add,exp_log (by positivity : 0<(M:ℝ))]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show J ≤ M by omega)) (by positivity)
      apply exp_le_exp.mpr
      linarith only [h₅,mul_le_mul_of_nonneg_right (min_le_right c (log 2))
        (Nat.cast_nonneg (α:=ℝ) h),log_nonneg (show 1 ≤ (M:ℝ) by exact_mod_cast
          (show 1 ≤ M by omega))]
    rw [mul_comm (log 2),exp_nat_mul,exp_log (by norm_num)] at h₆
    exact_mod_cast h₆
  · have h₆ : (↑(J*M:ℕ):ℝ)+1 ≤ (M:ℝ)^2 := by
      exact_mod_cast (show J*M+1 ≤ M^2 by
        have := Nat.mul_le_mul_right M hm
        rw [Nat.add_mul,one_mul] at this
        rw [sq]
        omega)
    apply le_trans (b:=exp (7*log M))
    · rw [show (7:ℝ)=↑(7:ℕ) by norm_num,exp_nat_mul,exp_log (by positivity)]
      apply le_trans (b:=(M:ℝ)*((M:ℝ)^2)^3)
      · exact mul_le_mul (by exact_mod_cast hm') (pow_le_pow_left₀ (by positivity) h₆ _) (by positivity) (by positivity)
      exact le_of_eq (by ring)
    apply exp_le_exp.mpr
    linarith only [h₅,mul_le_mul_of_nonneg_right (min_le_left c (log 2))
      (Nat.cast_nonneg (α:=ℝ) h),log_nonneg (show 1 ≤ (M:ℝ) by exact_mod_cast
        (show 1 ≤ M by omega))]

end Bounds.Wide
