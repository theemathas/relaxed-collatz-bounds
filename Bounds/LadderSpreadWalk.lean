import Bounds.LadderSpreadPhase
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# Fourier cancellation by a finite family of walks

Each step adds one independent digit per coordinate. Every nonzero
frequency under consideration contracts by at least a factor of
two, since at least one coordinate has a separated phase.
-/

namespace Bounds.Spread
open Finset

def linear {N : ℕ} (r : ℚ) (a : Fin N → ℤ) : ℚ :=
  ∑ i, (a i:ℚ) * r^i.val

abbrev Walk (N D K : ℕ) := Fin K → Fin N → Fin D

def counts {N D K : ℕ} (u : Walk N D K) (i : Fin N) : ℤ :=
  ∑ j, ((u j i).val:ℤ)

theorem counts_bound {N D K : ℕ} (u : Walk N D K) (i : Fin N) :
    (counts u i).natAbs ≤ K*D := by
  have h : counts u i ≤ K*(D:ℤ) := by
    have h' (j : Fin K) : ((u j i).val:ℤ) ≤ D := by exact_mod_cast (u j i).isLt.le
    simpa [counts] using sum_le_sum (s:=univ) (fun j _ => h' j)
  have h' : 0 ≤ counts u i := sum_nonneg (fun _ _ => by positivity)
  exact_mod_cast (show ((counts u i).natAbs:ℤ) ≤ K*(D:ℤ) by omega)

private theorem phase_sum {α : Type} (s : Finset α) (x : α → ℚ) :
    phase (∑ a ∈ s, x a) = ∏ a ∈ s, phase (x a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, prod_insert ha, phase_add, ih]

private theorem phase_steps {N D K : ℕ} (r x : ℚ) (u : Walk N D K) :
    phase (x * linear r (counts u)) =
      ∏ j, ∏ i, phase ((u j i).val * (x*r^i.val)) := by
  have h : x * linear r (counts u) =
      ∑ j, ∑ i, (u j i).val * (x*r^i.val) := by
    unfold linear counts
    push_cast
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  simp only [h,phase_sum]

theorem walk_sum {N D K : ℕ} (r x : ℚ) :
    (∑ u : Walk N D K, phase (x * linear r (counts u))) =
      (∏ i : Fin N, wave D (x*r^i.val))^K := by
  have h (i : Fin N) : wave D (x*r^i.val) =
      ∑ d : Fin D, phase (d.val * (x*r^i.val)) :=
    (Fin.sum_univ_eq_sum_range (fun j => phase (j * (x*r^i.val))) D).symm
  simp_rw [phase_steps, h]
  rw [Fintype.prod_sum]
  rw [show ∀ z : ℂ, z^K = ∏ _ : Fin K, z by intro z; simp]
  rw [Fintype.prod_sum]

theorem walk_cancel {N D K : ℕ} {r x : ℚ}
    (h : ∃ i : Fin N, ∀ z : ℤ, 1 ≤ (D:ℚ)*|x*r^i.val-z|) :
    (2:ℝ)^K * ‖∑ u : Walk N D K, phase (x * linear r (counts u))‖ ≤
      Fintype.card (Walk N D K) := by
  obtain ⟨i,hi⟩ := h
  have he : 2 * ‖∏ j : Fin N, wave D (x*r^j.val)‖ ≤ (D:ℝ)^N := by
    rw [norm_prod]
    calc
      _ = ∏ j : Fin N, (if j=i then (2:ℝ) else 1)*‖wave D (x*r^j.val)‖ := by
        rw [prod_mul_distrib,prod_ite_eq' _ i (fun _ => (2:ℝ)),if_pos (mem_univ _)]
      _ ≤ ∏ _j : Fin N, (D:ℝ) := by
        apply prod_le_prod
        · intro j _
          split <;> positivity
        · intro j _
          by_cases hj : j = i
          · subst j
            simpa using wave_close hi D
          · simpa [hj] using wave_norm D (x*r^j.val)
      _ = _ := by simp
  rw [walk_sum,norm_pow,← mul_pow]
  simp only [Walk,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) he K

theorem walk_shift {N D K : ℕ} {r x : ℚ} (y : ℚ)
    (h : ∃ i : Fin N, ∀ z : ℤ, 1 ≤ (D:ℚ)*|x*r^i.val-z|) :
    (2:ℝ)^K * ‖∑ u : Walk N D K, phase (x * (linear r (counts u)-y))‖ ≤
      Fintype.card (Walk N D K) := by
  simp_rw [mul_sub,sub_eq_add_neg,phase_add]
  rw [← sum_mul,norm_mul,norm_phase,mul_one]
  exact walk_cancel h

end Bounds.Spread
