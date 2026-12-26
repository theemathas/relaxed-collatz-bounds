import Bounds.Ladder
import Bounds.Saving

/-! Explicit saving over the uniform quadratic bound on total operations.
Squaring both sides lets us express the result without real arithmetic. -/

namespace Bounds

theorem ladder_estimate (s : ℕ) (hs : 1000000 ≤ s) :
    SampleEstimate s (2^(4*s^2)) 100000 :=
  fun hl hj hk hx hx' h => ladder hs le_rfl hl hj hk hx hx' h

/-- With L = floor(log₂ x), this bounds the minimum number of single operations
by O(L²/√log L) uniformly for all sufficiently large positive x. -/
theorem tau_saving :
    ∃ C : ℕ, ∀ x, 0 < x →
      Nat.log 2 (Nat.log 2 x) * (tau x)^2 ≤ C * (Nat.log 2 x)^4 :=
  Saving.transfer sparseProfiles ladder_estimate

theorem steps_saving :
    ∃ C : ℕ, ∀ x, 0 < x → ∃ t, Steps t x 1 ∧
      Nat.log 2 (Nat.log 2 x) * t^2 ≤ C * (Nat.log 2 x)^4 := by
  obtain ⟨C,h⟩ := tau_saving
  exact ⟨C, fun x hx => ⟨tau x,tau_attained hx,h x hx⟩⟩

end Bounds
