import Bounds.LadderSingleLaunch

/-!
# Finite-horizon comparison

Subtract the ordinary expectation and add a time charge of q
per halving. The resulting expected score is bounded by q times
the potential whenever the lead m pays all remaining time charges.
The induction terminates at an empty horizon or upon reaching m.
-/

noncomputable section
namespace Bounds.Single
open Density Price

variable {m n k x y s : ℕ} {q : ℝ}

def Bound (m n : ℕ) (q : ℝ) : Prop :=
  ∀ k x y s : ℕ, k ≤ m → s%2 ≠ 0 →
    score n k x y s ≤ n/2 + q*((F m k x y:ℝ)-n)

theorem Bound.base (h : Bound m n q) : Single.base n ≤ n/2 + q*((V m 0:ℝ)-n) := by
  simpa only [score_start,F_zero] using h 0 0 0 1 (Nat.zero_le _) (by decide)

theorem Bound.zero (h : Bound m n q) (hm : 0 < m) (hq : 0 ≤ q) :
    Single.base (n+5) ≤ ((n:ℝ)+5)/2 + q*((V m 0:ℝ)-((n:ℝ)+5)) := by
  have h₁ := h 1 26 8 9 hm (by decide)
  have h₂ : (F m 1 26 8:ℝ)+160 ≤ V m 0 := by
    exact_mod_cast (Nat.add_le_add_right (F_le m 1 26 8) 160).trans_eq (V_start hm).symm
  linarith only [launch n,h.base,h₁,mul_le_mul_of_nonneg_left h₂ hq]

theorem Bound.branch (h : Bound m n q) (hm : k < m) (hs : s%2 ≠ 0) (x y : ℕ) :
    Single.branch n k x y s ≤ n/2 + q*((F m (gap k x y) (step x) (step y):ℝ)-n) :=
  h _ _ _ _ (by unfold gap; omega) (odd_left _ hs)

theorem Bound.walk (h : Bound m n q) (hk : 0 < k) (hm : k < m)
    (hq : 0 ≤ q) (hs : s%2 ≠ 0) (x y : ℕ) :
    score (n+1) k x y s ≤ ((n:ℝ)+1)/2 + q*((F m k x y:ℝ)-((n:ℝ)+1)) := by
  have h₁ := h.branch hm hs x y
  have h₂ := h.branch hm hs (x+3^k*s) (y+s)
  have h₃ : (F m (gap k x y) (step x) (step y):ℝ) +
      (F m (gap k (x+3^k*s) (y+s)) (step (x+3^k*s)) (step (y+s)):ℝ) + 2 ≤
        2*(F m k x y:ℝ) := by exact_mod_cast F_step hk hm hs x y
  linarith only [h₁,h₂,score_step hk hs n x y,mul_le_mul_of_nonneg_left h₃ hq]

/-- Subtracting the potential cancels the expected ordinary up cost. -/
theorem comparison (hm : 0 < m) (hq : 0 ≤ q) (hn : q*n ≤ m) : Bound m n q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k x y s hk hs
    have hsub (j : ℕ) (hj : j < n) : Bound m j q :=
      ih j hj ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj.le) hq).trans hn)
    by_cases he : k=m
    · subst k
      rw [F_last,Nat.cast_zero]
      linarith only [score_final hs n m x y,hn]
    by_cases hz : k=0
    · subst k
      rw [F_zero]
      by_cases hn' : 5 ≤ n
      · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le' hn'
        apply (score_zero hs _ _ _).trans
        rw [Nat.cast_add,Nat.cast_ofNat]
        exact (hsub w (by omega)).zero hm hq
      have hv : 0 ≤ (V m 0:ℝ)-n := sub_nonneg.mpr (by
        exact_mod_cast (show n ≤ V m 0 by rw [V_start hm]; omega))
      simpa only [Nat.cast_zero,sub_zero] using
        (score_final hs n 0 x y).trans (le_add_of_nonneg_right (mul_nonneg hq hv))
    cases n with
    | zero =>
      rw [Nat.cast_zero,zero_div,zero_add,sub_zero]
      apply (score_final hs 0 k x y).trans
      rw [Nat.cast_zero,zero_div]
      exact (sub_nonpos.mpr (Nat.cast_nonneg k)).trans (by positivity)
    | succ n =>
      rw [Nat.cast_succ]
      exact (hsub n (by omega)).walk (by omega) (by omega) hq hs x y

end Bounds.Single
