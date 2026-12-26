import Bounds.BudgetScore
import Bounds.BudgetStage

/-! Two linear tests enforce the simultaneous hard caps.
Truncating to a maximum-gain mark improves both tests. -/

noncomputable section
namespace Bounds.Budget
open Density Real

def timeScore (C : ℝ) : Score := ⟨1+C*log 3,1-C*log 2,0⟩
def capScore (ρ : ℝ) : Score := ⟨ρ*log 3,-ρ*log 2,1⟩

variable {C ρ : ℝ} {b : ℕ}

def Bad (C ρ : ℝ) (P : Policy b) (x : ℕ) :=
  0 < (timeScore C).val P x ∨ 0 < (capScore ρ).val P x

theorem rare_bad {P : Policy b} (h₁ : P.length < C*P.gain) (h₂ : P.exc < ρ*P.gain) :
    ∃ d : ℝ, 0 < d ∧ ∀ n M : ℕ,
      mass M (Bad C ρ (P.copies n)) ≤ ((M:ℝ)+2^(b*n))*exp (1-d*n) := by
  have hl : (timeScore C).mean P < 0 := by
    unfold Policy.length Policy.gain at h₁
    simp only [Score.mean,timeScore]
    linarith only [h₁]
  have he : (capScore ρ).mean P < 0 := by
    unfold Policy.gain at h₂
    simp only [Score.mean,capScore]
    linarith only [h₂]
  obtain ⟨u,hu,gu⟩ := Score.upper hl
  obtain ⟨v,hv,gv⟩ := Score.upper he
  let d := min u v
  refine ⟨d,lt_min hu hv,fun n M => ?_⟩
  apply (mass_or _ _ _).trans
  apply (add_le_add (gu n M) (gv n M)).trans
  rw [←mul_add,sub_eq_add_neg,exp_add,← neg_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have gu' : exp (-u*n) ≤ exp (-d*n) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg n))
  have gv' : exp (-v*n) ≤ exp (-d*n) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg n))
  linarith only [gu',gv',mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos (-d*n)).le]

theorem make_block {P : Policy b} (hc : 0 < C) (hr : 0 ≤ ρ)
    (hb : C*log 2 ≤ b) (x : ℕ) (hg : ¬ Bad C ρ P x) : JointBlock C ρ (2^b) x := by
  obtain ⟨h₁,h₂⟩ := not_or.mp hg
  simp only [Score.val,timeScore,capScore,not_lt] at h₁ h₂
  have ht : (P.a x:ℝ)+b ≤ C*(-log (slope (P.a x) b)) := by
    rw [slope_log]
    linarith only [h₁]
  have he : (P.e x:ℝ) ≤ ρ*(-log (slope (P.a x) b)) := by
    rw [slope_log]
    linarith only [h₂]
  have hl : log 2 ≤ -log (slope (P.a x) b) :=
    le_of_mul_le_mul_left (by linarith only [hb,ht,Nat.cast_nonneg (α:=ℝ) (P.a x)]) hc
  have ha : P.a x ≤ b := by
    have hlog : log 2 < log 3 := log_lt_log (by norm_num) (by norm_num)
    rw [slope_log] at hl
    have h : (P.a x:ℝ) ≤ b := by
      apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ)<3))
      linarith only [hl,mul_le_mul_of_nonneg_left hlog.le (Nat.cast_nonneg b),
        log_pos (by norm_num : (1:ℝ)<2)]
    exact_mod_cast h
  obtain ⟨i,j,z,f,m,hi,hj,hf,hs⟩ := (P.path x).mark
  have h₃ := log_le_log (slope_pos _ _) hs
  refine ⟨i,j,z,f,m,?_,?_,?_,lt_of_le_of_lt (hi.trans ha) Nat.lt_two_pow_self,?_⟩
  · exact (Nat.cast_le.mpr hf).trans (he.trans (mul_le_mul_of_nonneg_left (neg_le_neg h₃) hr))
  · apply hs.trans
    apply (log_le_log_iff (slope_pos _ _) (by norm_num : (0:ℝ)<1/2)).mp
    rw [log_div (by norm_num) (by norm_num),log_one]
    linarith only [hl]
  · push_cast
    apply (slope_floor i j).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) (slope_pos i j).le
  exact (add_le_add (Nat.cast_le.mpr hi) (Nat.cast_le.mpr hj)).trans
    (ht.trans (mul_le_mul_of_nonneg_left (neg_le_neg h₃) hc.le))

end Bounds.Budget
