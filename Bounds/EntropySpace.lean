import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The rational solution space of the short relations among a family of integers.
Functions are extended by zero outside the sample to allow translations and restrictions. -/

namespace Bounds.Entropy
open Finset Module

def S (U : Finset ℕ) (W : ℕ → ℤ) (G : ℕ) : Submodule ℚ (ℕ → ℚ) where
  carrier := {x | (∀ i, i ∉ U → x i = 0) ∧
    ∀ a : ℕ → ℤ, (∀ i ∈ U, (a i).natAbs ≤ 2^G) →
      (∑ i ∈ U, a i * W i) = 0 → (∑ i ∈ U, (a i : ℚ) * x i) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    refine ⟨fun i hi => by simp [hx.1 i hi, hy.1 i hi], ?_⟩
    intro a ha hw
    simp only [Pi.add_apply, mul_add, sum_add_distrib, hx.2 a ha hw, hy.2 a ha hw, add_zero]
  smul_mem' := by
    intro c x hx
    refine ⟨fun i hi => by simp [hx.1 i hi], ?_⟩
    intro a ha hw
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum, hx.2 a ha hw, mul_zero]

variable {U : Finset ℕ} {W : ℕ → ℤ} {G : ℕ}

theorem mem_S {x : ℕ → ℚ} : x ∈ S U W G ↔ (∀ i, i ∉ U → x i = 0) ∧
    ∀ a : ℕ → ℤ, (∀ i ∈ U, (a i).natAbs ≤ 2^G) →
      (∑ i ∈ U, a i * W i) = 0 → (∑ i ∈ U, (a i : ℚ) * x i) = 0 := Iff.rfl

def restrictS (U : Finset ℕ) (W : ℕ → ℤ) (G : ℕ) : S U W G →ₗ[ℚ] (U → ℚ) where
  toFun x i := x.val i.val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem injective_restrictS : Function.Injective (restrictS U W G) := by
  intro x y h
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ U
  · exact congrFun h ⟨i, hi⟩
  · exact ((mem_S.mp x.property).1 i hi).trans ((mem_S.mp y.property).1 i hi).symm

instance : FiniteDimensional ℚ (S U W G) :=
  FiniteDimensional.of_injective _ injective_restrictS

theorem finrank_S_le : finrank ℚ (S U W G) ≤ U.card := by
  simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_injective
    (f := restrictS U W G) injective_restrictS

end Bounds.Entropy
