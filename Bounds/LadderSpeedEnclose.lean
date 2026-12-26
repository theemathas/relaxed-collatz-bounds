import Bounds.LadderSpeedCertificate

/-! A single finite, rational verifier of arbitrary accuracy. -/

namespace Bounds.Speed.Certificate
open Density

def left (c : ℚ) (B C H : ℕ) : ℚ :=
  if check c B C H then lower c B else 0

def verify (ε : ℚ) (c : ℚ) (B C H n : ℕ) : Bool :=
  decide (upper n - left c B C H < ε)

theorem left_le (c : ℚ) (B C H : ℕ) : (left c B C H:ℝ) ≤ μ := by
  unfold left
  split
  · exact sound (by assumption)
  · simpa using μ_nonneg

/-- Every accepted interval contains the minimum-up speed. -/
theorem verify_sound {ε c : ℚ} {B C H n : ℕ} (h : verify ε c B C H n = true) :
    (left c B C H:ℝ) ≤ μ ∧ μ ≤ upper n ∧ upper n - left c B C H < ε :=
  ⟨left_le ..,le_upper _,of_decide_eq_true h⟩

/-- Exhaustive enumeration of finite tuples eventually accepts
for any positive rational error budget. -/
theorem verify_complete {ε : ℚ} (he : 0 < ε) :
    ∃ (c : ℚ) (B C H n : ℕ), verify ε c B C H n = true := by
  have he' : (0:ℝ)<ε := by exact_mod_cast he
  obtain ⟨n,hn⟩ := upper_iff.mp (show μ < μ+ε/2 by linarith)
  have hl : ∃ (c : ℚ) (B C H : ℕ), μ-ε/2 < (left c B C H:ℝ) := by
    by_cases h : 0 ≤ μ-ε/2
    · obtain ⟨c,B,C,H,ht,hc⟩ := (lower_iff h).mp (by linarith)
      exact ⟨c,B,C,H,by simpa [left,ht] using hc⟩
    · refine ⟨0,0,0,0,?_⟩
      have hx : left 0 0 0 0 = 0 := by
        unfold left
        split
        · simp [lower]
        · rfl
      rw [hx,Rat.cast_zero]
      exact lt_of_not_ge h
  obtain ⟨c,B,C,H,hc⟩ := hl
  refine ⟨c,B,C,H,n,decide_eq_true ?_⟩
  exact_mod_cast (show (upper n:ℝ)-(left c B C H:ℝ) < ε by linarith)

end Bounds.Speed.Certificate
