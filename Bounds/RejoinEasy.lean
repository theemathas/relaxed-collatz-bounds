import Bounds.RejoinSum
import Bounds.DensityParity

/-! The ordinary comparison gives a fixed positive fraction for
the upper range of thresholds. -/
noncomputable section
namespace Bounds.Rejoin
open Real Density

theorem easy {n t : ℕ} (h : 2^n < 3^t) : (2:ℝ)^n ≤ 51*low n t := by
  have he : 3*n ≤ 5*t := by
    have h₁ := Nat.pow_le_pow_left h.le 3
    rw [←pow_mul,←pow_mul,mul_comm t,pow_mul 3] at h₁
    have h₂ := h₁.trans (Nat.pow_le_pow_left (by decide : 3^3 ≤ 2^5) t)
    rw [←pow_mul] at h₂
    rw [mul_comm 3]
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h₂
  rcases n.eq_zero_or_pos with e|hn
  · subst n
    norm_num [low,mass]
  have h₁ := mass_high_block n 0 (by norm_num : (0:ℝ) ≤ 1/5)
  simp only [zero_add] at h₁
  have hh : exp (-((1/5:ℝ)^2/2)*n) ≤ 50/51 := by
    rw [neg_mul,exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith only [add_one_le_exp (((1/5:ℝ)^2/2)*n),
      show (1:ℝ) ≤ n by exact_mod_cast hn]
  have h₂ : (2:ℝ)^n ≤ low n t + mass (2^n) (High n (1/5)) := by
    have eq : mass (2^n) (fun _ => True) = (2:ℝ)^n := by simp [mass]
    rw [←eq]
    apply le_trans _ (mass_or _ _ _)
    apply mass_mono le_rfl
    intro x _ _
    obtain ⟨y,q⟩ := ups_trace n x
    rcases le_or_gt (ups n x) t with h|h
    · exact .inl ((best_le q.runs).trans h)
    right
    unfold High
    linarith only [show (3:ℝ)*n ≤ 5*t by exact_mod_cast he,
      show (t:ℝ) < ups n x by exact_mod_cast h]
  linarith only [h₂,h₁,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^n)]

end Bounds.Rejoin
