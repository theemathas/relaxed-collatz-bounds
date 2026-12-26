import Bounds.LadderScale
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finding many indices separated from the given list of exponents. -/

namespace Bounds.Ladder
open Finset

/-- No exponent in the list lies within G bits of b. -/
def Separated {J : ℕ} (G : ℕ) (j : Fin J → ℕ) (b : ℕ) : Prop :=
  ∀ i, j i + G ≤ b ∨ b + G ≤ j i

open scoped Classical in
private theorem bad_card {J G : ℕ} (j : Fin J → ℕ) (u X : ℕ) :
    #{b ∈ range X | ¬Separated G j (b+u)} ≤ J*(2*G+1) := by
  let I (i : Fin J) := Icc (j i-u-G) (j i+G-u)
  have hsub : {b ∈ range X | ¬Separated G j (b+u)} ⊆ univ.biUnion I := by
    intro b hb
    have h := (mem_filter.mp hb).2
    unfold Separated at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    obtain ⟨h₁,h₂⟩ := not_or.mp hi
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ i, (I i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin J, (2*G+1) := by
      refine sum_le_sum (fun i _ => ?_)
      unfold I
      rw [Nat.card_Icc]
      omega
    _ = _ := by simp

open scoped Classical in
theorem select_half {J G n : ℕ} (j : Fin J → ℕ) (v : ℕ) :
    ∃ b ≤ 2*(J*(2*G+1)), ∃ U ⊆ range n,
      n ≤ 2*U.card ∧ ∀ i ∈ U, Separated G j (b+v*i) := by
  let X := 2*(J*(2*G+1))+1
  let S (b : ℕ) := {i ∈ range n | Separated G j (b+v*i)}
  have he (i : ℕ) : X ≤ 2*#{b ∈ range X | Separated G j (b+v*i)} := by
    have hh := card_filter_add_card_filter_not (s := range X)
      (fun b => Separated G j (b+v*i))
    have := bad_card (G:=G) j (v*i) X
    rw [card_range] at hh
    unfold X at *
    omega
  have hm : (∑ b ∈ range X, (S b).card) =
      ∑ i ∈ range n, #{b ∈ range X | Separated G j (b+v*i)} := by
    unfold S
    have hf (p : ℕ → Prop) [DecidablePred p] (s : Finset ℕ) :
        #{i ∈ s | p i} = ∑ i ∈ s, if p i then (1:ℕ) else 0 := by
      simpa only [Nat.cast_id] using (sum_boole (R:=ℕ) p s).symm
    simp_rw [hf]
    rw [sum_comm]
  by_contra! h
  have hs : (∑ b ∈ range X, 2*(S b).card) < ∑ _b ∈ range X, n := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by unfold X;omega))
    intro b hb
    have hb' := Nat.le_of_lt_succ (mem_range.mp hb)
    by_contra! hlt
    obtain ⟨i,hi,hbad⟩ := h b hb' (S b) (filter_subset _ _) hlt
    exact hbad (mem_filter.mp hi).2
  rw [← mul_sum, hm,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm X] at hs
  have ht := sum_le_sum (s:=range n) (fun i _ => he i)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id, ← mul_sum] at ht
  exact hs.not_ge ht

end Bounds.Ladder
