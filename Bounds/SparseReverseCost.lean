import Bounds.SparseReverseProfile
import Bounds.Length

/-! Minimum total number of operations from 1 to a unit target. -/

namespace Bounds
open RelaxedCollatz
open scoped Classical

private theorem reverse_solution {y : ℕ} (hy : y%3 ≠ 0) : ∃ n, Within 1 y n := by
  obtain ⟨K,h⟩ := Inverse.quadratic
  exact ⟨K*(Nat.log 2 y)^2,h y hy⟩

/-- The minimum from 1 to y. Extended by zero when 3 divides y. -/
noncomputable def reverseTau (y : ℕ) : ℕ :=
  if h : y%3 ≠ 0 then Nat.find (reverse_solution h) else 0

theorem reverseTau_attained {y : ℕ} (hy : y%3 ≠ 0) : Within 1 y (reverseTau y) := by
  rw [reverseTau,dif_pos hy]
  exact Nat.find_spec (reverse_solution hy)

theorem reverseTau_le {y n : ℕ} (p : Within 1 y n) : reverseTau y ≤ n := by
  unfold reverseTau
  split
  · exact Nat.find_min' _ p
  · exact Nat.zero_le _

theorem reverseTau_path {x y a b : ℕ} (hx : x%3 ≠ 0) (p : Runs x a b y) :
    reverseTau y ≤ a+b+reverseTau x := by
  rw [Nat.add_comm]
  exact reverseTau_le ((reverseTau_attained hx).append ⟨_,_,p,le_rfl⟩)

theorem reverseTau_base : ∃ K : ℕ, ∀ y, 0 < y → reverseTau y ≤ K*(Nat.log 2 y)^2 := by
  obtain ⟨K,h⟩ := Inverse.quadratic
  refine ⟨K,?_⟩
  intro y _
  by_cases hy : y%3 ≠ 0
  · exact reverseTau_le (h y hy)
  · rw [reverseTau,dif_neg hy]
    exact Nat.zero_le _

theorem pair_path {x y : ℕ} (hx : 0 < x) (hy : y%3 ≠ 0) :
    Within x y (tau x + reverseTau y) := by
  obtain ⟨i,j,p,h⟩ := steps_runs (tau_attained hx)
  exact Within.append ⟨_,_,p,h.le⟩ (reverseTau_attained hy)

end Bounds
