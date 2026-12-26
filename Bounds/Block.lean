import Bounds.Rules
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-! Sparse affine expansions. The complexity parameters J and K must
be independent of the input and its logarithm L. A block may consist
of many decreases, with each term ratio bounded in both directions. -/
namespace Bounds
open RelaxedCollatz

def SparseEq (J K L x y a b : ℕ) : Prop :=
  ∃ (D : ℕ) (c : Fin J → ℤ) (i j : Fin J → ℕ),
    0 < D ∧ D ≤ K ∧
    (∀ t, (c t).natAbs ≤ K ∧ i t ≤ K*(L+1) ∧ j t ≤ K*(L+1) ∧
      1 ≤ K * ratio (i t) (j t) ∧ ratio (i t) (j t) ≤ K) ∧
    (D:ℚ)*x + ∑ t, (c t:ℚ)*ratio (i t) (j t) = D * ratio a b * y

def BlockAt (m J K : ℕ) : Prop :=
  ∀ L x : ℕ, 0 < x → Nat.log 2 x ≤ L →
    Within x 1 (K*(L+1)) ∨
    ∃ y a b : ℕ, Runs x a b y ∧ 2^m*y ≤ x ∧ a ≤ b ∧ a+b ≤ K*(L+1) ∧
      SparseEq J K L x y a b

def SparseBlocks : Prop :=
  ∀ m : ℕ, ∃ J K : ℕ, 0 < K ∧ BlockAt m J K

def LinearBlocks : Prop :=
  ∃ c : ℕ, ∀ m : ℕ, ∃ J K : ℕ, J ≤ c*(m+1) ∧ 0 < K ∧ BlockAt m J K

theorem LinearBlocks.sparse (h : LinearBlocks) : SparseBlocks := by
  obtain ⟨_,h⟩ := h
  intro m
  obtain ⟨J,K,_,hk,p⟩ := h m
  exact ⟨J,K,hk,p⟩

end Bounds
