import Bounds.LadderPriceCertificate

/-! Finite rational enclosures of the average up rate at a rational price. -/

namespace Bounds.Price.Certificate

def left (t c : ℚ) (B C H : ℕ) : ℚ :=
  if check t c B C H then lower c B else 0

def verify (t ε c : ℚ) (B C H n : ℕ) : Bool :=
  decide (upper t n - left t c B C H < ε)

variable {t ε c : ℚ} {B C H n : ℕ}

theorem left_le (ht : 0 ≤ (t:ℝ)) (c : ℚ) (B C H : ℕ) :
    (left t c B C H:ℝ) ≤ μ t := by
  unfold left
  split
  · exact sound ht (by assumption)
  · simpa using μ_nonneg t ht

theorem verify_sound (ht : 0 ≤ (t:ℝ)) (h : verify t ε c B C H n = true) :
    (left t c B C H:ℝ) ≤ μ t ∧ μ t ≤ upper t n ∧ upper t n - left t c B C H < ε :=
  ⟨left_le ht ..,le_upper ht _,of_decide_eq_true h⟩

theorem exists_left (ht : 0 ≤ (t:ℝ)) {p : ℝ} (h : p < μ t) :
    ∃ (c : ℚ) (B C H : ℕ), p < (left t c B C H:ℝ) := by
  by_cases hp : 0 ≤ p
  · obtain ⟨c,B,C,H,ht',hc⟩ := (lower_iff ht hp).mp h
    exact ⟨c,B,C,H,by simpa [left,ht'] using hc⟩
  · refine ⟨0,0,0,0,?_⟩
    have hx : left t 0 0 0 0 = 0 := by
      unfold left
      split
      · simp [lower]
      · rfl
    rw [hx,Rat.cast_zero]
    exact lt_of_not_ge hp

theorem verify_complete (ht : 0 ≤ (t:ℝ)) (he : 0 < ε) :
    ∃ (c : ℚ) (B C H n : ℕ), verify t ε c B C H n = true := by
  have he' : (0:ℝ)<ε := by exact_mod_cast he
  obtain ⟨n,hn⟩ := (upper_iff ht).mp (show μ t < μ t+ε/2 by linarith)
  obtain ⟨c,B,C,H,hc⟩ := exists_left ht (show μ t-ε/2 < μ t by linarith)
  refine ⟨c,B,C,H,n,decide_eq_true ?_⟩
  exact_mod_cast (show (upper t n:ℝ)-(left t c B C H:ℝ) < ε by linarith)

#print axioms verify_sound
#print axioms verify_complete

end Bounds.Price.Certificate
