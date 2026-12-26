import Bounds.SpeedRecordRestart

/-! Uniform tilted first-passage data for an arbitrary word. -/

noncomputable section
namespace Bounds.Speed
open RelaxedCollatz Density

variable {c : ℝ} {x y a b i m h : ℕ}

theorem pure_down (p : Runs x a b y) (ha : a = 0) : x = 2^b*y := by
  induction p with
  | nil => simp
  | up => omega
  | down _ ih =>
    rw [ih ha,pow_succ',mul_assoc]

theorem Chain.pure {f w : ℕ → ℕ} (s : Chain c x a m f w) (hc : 2 ≤ c)
    (ht : i+h ≤ m) (hf : f (i+h) = f i) :
    ∃ l : ℕ, l ≤ 4 ∧ 2^h ∣ (3^(f i)*x/2^(mark c i (f i)) + l) := by
  obtain ⟨l,hl,he⟩ := (s.initial i (by omega)).read
  have p := s.segment hc (Nat.le_add_right i h) ht
  rw [hf,show mark c (i+h) (f i) - mark c i (f i) = h by unfold mark; omega] at p
  exact ⟨l,by omega,w (i+h),he.symm.trans (pure_down p (by omega))⟩

theorem marks (hc : 2 ≤ c) (p : Runs x a b y) (hm : mark c m a ≤ b) :
    ∃ f, Marks c x a m f := by
  obtain ⟨f,w,s⟩ := chain hc p hm
  exact ⟨f,s.mono,s.le,fun _ _ => s.pure hc,fun _ _ _ => s.join hc⟩

end Bounds.Speed
