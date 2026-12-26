import Bounds.Block
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Exact sparse expansions with integer coefficients. Keep the number of
terms J apart from the bound K on coefficients and ratios. We use the
combined exponent budget n so it can be added along a path.
-/

namespace Bounds.Sparse
open RelaxedCollatz

def Expansion (J K n : ℕ) (d : ℚ) : Prop :=
  ∃ (c : Fin J → ℤ) (i j : Fin J → ℕ),
    (∀ t, (c t).natAbs ≤ K ∧ i t + j t ≤ n ∧
      1 ≤ K * ratio (i t) (j t) ∧ ratio (i t) (j t) ≤ K) ∧
    ∑ t, (c t:ℚ)*ratio (i t) (j t) = d

namespace Expansion

variable {J J' K K' n n' : ℕ} {d e : ℚ}

theorem zero (J n : ℕ) (hk : 0 < K) : Expansion J K n 0 := by
  have hk' : (1:ℚ) ≤ K := by exact_mod_cast hk
  exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => by simp [ratio,hk'],by simp⟩

theorem term (c : ℤ) (i j : ℕ) (hc : c.natAbs ≤ K) (hn : i+j ≤ n)
    (hl : 1 ≤ K * ratio i j) (hu : ratio i j ≤ K) :
    Expansion 1 K n (c*ratio i j) :=
  ⟨fun _ => c, fun _ => i, fun _ => j, fun _ => ⟨hc,hn,hl,hu⟩,Fin.sum_univ_one _⟩

theorem add (p : Expansion J K n d) (q : Expansion J' K n e) :
    Expansion (J+J') K n (d+e) := by
  obtain ⟨c,i,j,hc,he⟩ := p
  obtain ⟨f,r,s,hf,hd⟩ := q
  refine ⟨Fin.append c f,Fin.append i r,Fin.append j s,?_,?_⟩
  · refine Fin.addCases ?_ ?_
    · intro t
      simp only [Fin.append_left]
      exact hc t
    · intro t
      simp only [Fin.append_right]
      exact hf t
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,he,hd]

theorem mono (p : Expansion J K n d) (hk : K ≤ K') (hn : n ≤ n') :
    Expansion J K' n' d := by
  obtain ⟨c,i,j,h,he⟩ := p
  refine ⟨c,i,j,?_,he⟩
  intro t
  obtain ⟨hc,ht,hl,hu⟩ := h t
  have hk' : (K:ℚ) ≤ K' := by exact_mod_cast hk
  exact ⟨hc.trans hk,ht.trans hn,hl.trans
    (mul_le_mul_of_nonneg_right hk' (ratio_pos _ _).le),hu.trans hk'⟩

theorem weaken (p : Expansion J K n d) (hk : 0 < K) (hj : J ≤ J') (hn : n ≤ n') :
    Expansion J' K n' d := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hj
  simpa only [add_zero] using (p.mono le_rfl hn).add (zero u n' hk)

/-- Multiplying a suffix offset by the ratio of its prefix translates
both exponents and multiplies the uniform ratio bound. -/
theorem scale {a b M m : ℕ} (p : Expansion J K n d)
    (hab : a+b ≤ m) (hl : 1 ≤ ratio a b) (hu : ratio a b ≤ M) :
    Expansion J (M*K) (m+n) (ratio a b*d) := by
  obtain ⟨c,i,j,h,he⟩ := p
  have hm : 0 < M := by
    have : (1:ℚ) ≤ M := hl.trans hu
    exact_mod_cast this
  refine ⟨c,fun t => a+i t,fun t => b+j t,?_,?_⟩
  · intro t
    obtain ⟨hc,ht,hlo,hup⟩ := h t
    have hr := ratio_pos (i t) (j t)
    dsimp only
    rw [ratio_append]
    refine ⟨hc.trans (Nat.le_mul_of_pos_left K hm),by omega,?_,?_⟩
    · have hc' : (K:ℚ) ≤ ((M*K:ℕ):ℚ) := by exact_mod_cast Nat.le_mul_of_pos_left K hm
      exact hlo.trans (mul_le_mul hc' (le_mul_of_one_le_left hr.le hl) hr.le (by positivity))
    · rw [Nat.cast_mul]
      exact mul_le_mul hu hup hr.le (by positivity)
  · rw [← he,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro t _
    rw [ratio_append]
    ring

/-- The common denominator in the block theorem can be taken to be one. -/
theorem sparseEq {L x y a b : ℕ} (p : Expansion J K n (ratio a b*y-x))
    (hk : 0 < K) (hn : n ≤ K*(L+1)) :
    SparseEq J K L x y a b := by
  obtain ⟨c,i,j,h,he⟩ := p
  refine ⟨1,c,i,j,by decide,hk,?_,?_⟩
  · intro t
    obtain ⟨hc,ht,hl,hu⟩ := h t
    exact ⟨hc,by omega,by omega,hl,hu⟩
  · rw [he,Nat.cast_one]
    ring

end Expansion

end Bounds.Sparse
