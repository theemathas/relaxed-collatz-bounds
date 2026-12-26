import Bounds.RidoutBoxBasic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! A finite integer kernel vector with a bound independent of the selected rows. -/

namespace Bounds.Ridout
open Finset

private theorem null_vec {ι κ : Type} [Fintype ι] [Fintype κ]
    {A H : ℕ} (ha : Fintype.card ι*H+2 ≤ A)
    (hd : 2*Fintype.card κ < Fintype.card ι)
    (f : ι → κ → ℕ) (hf : ∀ i j, f i j ≤ H) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ (∀ i, (z i).natAbs ≤ A) ∧
      ∀ j, ∑ i, z i * (f i j:ℤ) = 0 := by
  classical
  let B := Fintype.card ι*H*A
  let g (x : ι → Fin A) (j : κ) : Fin (B+1) := ⟨∑ i, (x i).val*f i j, by
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∑ _ : ι, A*H := sum_le_sum fun i _ => Nat.mul_le_mul (x i).isLt.le (hf i j)
      _ = B := by simp [B]; ac_rfl⟩

  have hb : B+1 ≤ A^2 := by
    unfold B
    nlinarith [Nat.mul_le_mul_right A ha]
  obtain ⟨x,y,hne,hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    apply (Nat.pow_le_pow_left hb _).trans_lt
    rw [←pow_mul]
    exact pow_lt_pow_right₀ (by omega) hd)
  let z (i) : ℤ := (x i).val - (y i).val
  refine ⟨z,?_,?_,?_⟩
  · intro h
    apply hne
    funext i
    have he := congrFun h i
    simp only [z, Pi.zero_apply] at he
    exact Fin.ext (by omega)
  · intro i
    have := (x i).isLt
    have := (y i).isLt
    unfold z
    omega
  · intro j
    have he : ∑ i, (x i).val*f i j = ∑ i, (y i).val*f i j :=
      congrArg Fin.val (congrFun hxy j)
    simp only [z, sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr (by exact_mod_cast he)

theorem null_box {α : Type} [Fintype α] (U V : Finset α) {H : ℕ}
    (hd : 2*V.card < U.card) (f : α → α → ℕ) (hf : ∀ i j, f i j ≤ H) :
    ∃ c : α → ℤ, c ≠ 0 ∧ (∀ v, (c v).natAbs ≤ Fintype.card α * H + 2) ∧
      (∀ v, c v ≠ 0 → v ∈ U) ∧ ∀ h ∈ V, ∑ v, c v * (f v h:ℤ) = 0 := by
  classical
  obtain ⟨z,hz,hb,he⟩ :=
    null_vec (A:=Fintype.card α * H + 2) (H:=H) (ι:=U) (κ:=V)
      (by rw [Fintype.card_coe]; gcongr; exact card_le_univ _)
      (by simpa only [Fintype.card_coe] using hd)
      (fun i j => f i.val j.val) (fun i j => hf _ _)
  let c (v : α) := if hv : v ∈ U then z ⟨v,hv⟩ else 0
  have hs (v : α) (hv : v ∉ U) : c v = 0 := dif_neg hv
  refine ⟨c,?_,?_,fun v hv => Classical.byContradiction fun h => hv (hs v h),?_⟩
  · intro h
    apply hz
    funext v
    simpa [c,v.property] using congrFun h v.val
  · intro v
    by_cases hv : v ∈ U
    · simpa [c,hv] using hb ⟨v,hv⟩
    simp [hs v hv]
  · intro j hj
    rw [← sum_subset (subset_univ U) (fun v _ hv => by simp [hs v hv])]
    rw [← sum_attach]
    simpa [c] using he ⟨j,hj⟩

end Bounds.Ridout
