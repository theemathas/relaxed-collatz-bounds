import Bounds.MomentPairs
import Bounds.LadderMoment

/-! Unconditional single-operation bounds from the moment argument. -/
namespace Bounds
open RelaxedCollatz

theorem momentArithmetic : Moment.Arithmetic := ladderMoment

/-- Binary floor logarithms throughout. The constant is independent of
the input, and the formula includes all positive integers. -/
theorem tau_moment :
    ∃ C : ℕ, ∀ x, 0 < x → let L := Nat.log 2 x; Nat.log 2 L*tau x ≤ C * (Nat.log 2 (Nat.log 2 L)+1) * L^2 :=
  Moment.cost momentArithmetic

theorem all_pairs_moment :
    ∃ C : ℕ, ∀ L x y, 0 < x → y%3 ≠ 0 → Nat.log 2 x ≤ L → Nat.log 2 y ≤ L →
      ∃ a b, Runs x a b y ∧ Nat.log 2 L*(a+b) ≤ C * (Nat.log 2 (Nat.log 2 L)+1) * L^2 :=
  Moment.pairs momentArithmetic

theorem Signed.moment {c : ℤ} (hc : c.natAbs.Coprime 6) :
    ∃ C, ∀ L x y : ℕ, 0 < x → 0 < 2*(x:ℤ)+c → y%3 ≠ 0 →
      Nat.log 2 x ≤ L → Nat.log 2 y ≤ L →
      (Signed.Orbit c x y ↔ ∃ a b, Signed.Counted c x a b y ∧
        Nat.log 2 L*(a+b) ≤ C * (Nat.log 2 (Nat.log 2 L)+1) * L^2) :=
  Moment.signed momentArithmetic hc

end Bounds
