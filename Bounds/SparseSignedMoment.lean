import Bounds.Moment
import Bounds.SparseSignedAll

/-! Quantitative reachability for all signed constants and all endpoints. -/

namespace Bounds.Signed

private theorem log_add_one (n : ℕ) : Nat.log 2 (n+1) ≤ Nat.log 2 n + 1 := by
  by_cases h : n = 0
  · simp [h]
  rw [← Nat.log_mul_base (by decide : 1<2) h]
  exact Nat.log_mono_right (by omega)

def momentShape : Shape 1 (fun L => (Nat.log 2 (Nat.log 2 L)+1)*L^2) where
  A := 2
  B := 8
  linear := by
    intro L
    by_cases h : L = 0
    · simp [h]
    rw [pow_one]
    calc
      _ ≤ L * (2*L) := Nat.mul_le_mul (Nat.log_le_self ..) (by omega)
      _ = 2 * (1 * L^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  grow := by
    intro L hL
    have h : Nat.log 2 (Nat.log 2 (L+1)) + 1 ≤ 2 * (Nat.log 2 (Nat.log 2 L)+1) := by
      have := (Nat.log_mono_right (log_add_one L)).trans (log_add_one (Nat.log 2 L))
      omega
    calc
      _ ≤ (2*(Nat.log 2 (Nat.log 2 L)+1))*(2*L)^2 :=
        Nat.mul_le_mul h (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring

/-- Fix any integer c, including zero and constants divisible by two or
three. Whenever a positive path exists from x to y, some such path has
the moment bound on the total number of individual operations. -/
theorem all_constants (c : ℤ) :
    ∃ C : ℕ, ∀ L x y : ℕ, Nat.log 2 x ≤ L → Nat.log 2 y ≤ L →
      (Path c x y ↔ ∃ a b, Counted c x a b y ∧
        Nat.log 2 L * (a+b) ≤ C * (Nat.log 2 (Nat.log 2 L)+1) * L^2) := by
  have base : ∀ {c : ℤ}, c.natAbs.Coprime 6 →
      ∃ C, Basic 1 (fun L => (Nat.log 2 (Nat.log 2 L)+1)*L^2) c C := by
    intro d hd
    obtain ⟨C,q⟩ := moment hd
    refine ⟨C,?_⟩
    intro L x y hx h hy hl hu ho
    simpa only [Fast,pow_one,Nat.mul_assoc] using (q L x y hx h hy hl hu).mp ho
  simpa only [AllPairs,pow_one,Nat.mul_assoc] using momentShape.transfer base c

end Bounds.Signed
