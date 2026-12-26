import Bounds.LadderRatioSampleRead
import Mathlib.Data.Fintype.Pigeonhole

/-!
# An exact relation between initial samples

For a degree budget d use d+1 independent digits. This handles
d=1 as well as the large-degree case. The coefficient height can
be reduced by two bits to absorb the inclusive degree convention
in the factor bound.
-/

namespace Bounds.Ratio
open Polynomial Finset

private def entry {d F : ℕ} (v : Fin (d+1) → Fin (2^F)) (i : ℕ) : ℕ :=
  if h : i < d+1 then (v ⟨i,h⟩).val else 0

private theorem entry_lt {d F : ℕ} (v : Fin (d+1) → Fin (2^F)) (i : ℕ) :
    entry v i < 2^F := by
  unfold entry
  split
  · exact Fin.isLt _
  · exact Nat.pow_pos (by decide)

private theorem data_bound {d F L : ℕ} (v : Fin (d+1) → Fin (2^F)) (W : ℕ → ℤ)
    (hd : d+1 ≤ L) (hW : ∀ i < d+1, W i ≤ (2:ℤ)^(4*L+1)) :
    (∑ i ∈ range (d+1), entry v i * (W i).toNat) < 2^(F+5*L+1) := by
  calc
    _ ≤ ∑ _i ∈ range (d+1), 2^F * 2^(4*L+1) := by
      apply sum_le_sum
      intro i hi
      exact Nat.mul_le_mul (entry_lt v i).le (Int.toNat_le.mpr (by
        exact_mod_cast hW i (mem_range.mp hi)))
    _ = (d+1) * (2^F * 2^(4*L+1)) := by simp
    _ < 2^L * (2^F * 2^(4*L+1)) :=
      Nat.mul_lt_mul_of_pos_right (hd.trans_lt Nat.lt_two_pow_self) (by positivity)
    _ = _ := by rw [← pow_add,← pow_add,show L+(F+(4*L+1)) = F+5*L+1 by omega]

theorem sample_relation {d L P : ℕ} {W : ℕ → ℤ}
    (hd : d+1 ≤ L) (hP : 10*L ≤ P*d)
    (hW : ∀ i < d+1, 0 ≤ W i ∧ W i ≤ (2:ℤ)^(4*L+1)) :
    ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ d ∧ Small p (P-2) ∧ readAt W 0 (rat p) = 0 := by
  let F := P-2
  let tab (v : Fin (d+1) → Fin (2^F)) : Fin (2^(F+5*L+1)) :=
    ⟨_,data_bound v W hd (fun i hi => (hW i hi).2)⟩
  have hc : Fintype.card (Fin (2^(F+5*L+1))) <
      Fintype.card (Fin (d+1) → Fin (2^F)) := by
    simp only [Fintype.card_fun,Fintype.card_fin,← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    have h₁ : P*d ≤ F*d + 2*d := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by unfold F; omega)
    rw [Nat.mul_succ]
    omega
  obtain ⟨v,w,hvw,he⟩ := Fintype.exists_ne_map_eq_of_card_lt tab hc
  let f (i : ℕ) := (entry v i:ℤ)-entry w i
  let p : ℤ[X] := ∑ i ∈ range (d+1), monomial i (f i)
  have hdeg : p.natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    exact fun i hi => (natDegree_monomial_le _).trans
      (Nat.le_of_lt_succ (mem_range.mp hi))
  have hcoeff (i : ℕ) (hi : i < d+1) : p.coeff i = f i := by
    unfold p
    rw [finset_sum_coeff]
    simp [coeff_monomial,hi]
  refine ⟨p,?_,hdeg,?_,?_⟩
  · intro h
    apply hvw
    funext i
    apply Fin.ext
    have h₁ := hcoeff i.val i.isLt
    rw [h,coeff_zero,eq_comm] at h₁
    simpa only [f,entry,dif_pos i.isLt,sub_eq_zero,Nat.cast_inj] using h₁
  · intro i
    by_cases hi : i < d+1
    · rw [hcoeff i hi]
      have hv : (entry v i:ℤ) < 2^F := by exact_mod_cast entry_lt v i
      have hw : (entry w i:ℤ) < 2^F := by exact_mod_cast entry_lt w i
      change |f i| ≤ 2^F
      rw [abs_le]
      unfold f
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),abs_zero]
      positivity
  · have h₁ : (∑ i ∈ range (d+1), entry v i * (W i).toNat) =
        ∑ i ∈ range (d+1), entry w i * (W i).toNat := congrArg Fin.val he
    have h₂ : (∑ i ∈ range (d+1), (entry v i:ℚ) * (W i).toNat) =
        ∑ i ∈ range (d+1), (entry w i:ℚ) * (W i).toNat := by exact_mod_cast h₁
    rw [readAt_range _ _ (N:=d+1) (by rw [degree_rat]; omega)]
    rw [← sub_eq_zero, ← sum_sub_distrib] at h₂
    refine Eq.trans (sum_congr rfl (fun i hi => ?_)) h₂
    have h₃ : (↑(W i).toNat:ℚ) = W i := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (hW i (mem_range.mp hi)).1]
    rw [h₃, Nat.add_zero, coeff_rat,hcoeff i (mem_range.mp hi)]
    unfold f
    push_cast
    ring

end Bounds.Ratio
