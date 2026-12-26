import Bounds.RidoutJets

/-! A simultaneous low-order nonzero moment for every bounded
integer coefficient array on a chosen anisotropic degree box. -/
noncomputable section
namespace Bounds.Ridout
open Finset
open scoped Classical

variable {n : ℕ} {d : Fin n → ℕ}

private theorem select_entry (c : Box d → ℤ) (hc : c ≠ 0) :
    ∃ w : Fin n → ℕ → ℚ, (∑ u, (c u:ℚ) * ∏ i, w i (u i).val) ≠ 0 := by
  obtain ⟨v,hv⟩ : ∃ v, c v ≠ 0 := by
    by_contra! h
    exact hc (funext h)
  refine ⟨fun i z => if z = (v i).val then 1 else 0,?_⟩
  rw [sum_eq_single v]
  · simpa using hv
  · intro u _ hu
    obtain ⟨i,hi⟩ : ∃ i, (u i).val ≠ (v i).val := by
      by_contra! h
      exact hu (funext fun i => Fin.ext (h i))
    rw [prod_eq_zero (mem_univ i) (by simp [hi]),mul_zero]
  simp

theorem detect (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : Fin n → ℕ, (∀ i, 0 < d i) ∧ ∀ C : ℕ, ∃ S : Finset ℚ,
      ∀ x : Fin n → ℚ, (∀ i, x i ∉ S) →
      ∀ c : Box d → ℤ, c ≠ 0 → (∀ v, (c v).natAbs ≤ C) →
        ∃ j : Fin n → ℕ, (∀ i, (j i:ℝ) ≤ ε * d i) ∧
        (∑ u, (c u:ℚ) * ∏ i, (((u i).val:ℚ)^(j i) * x i^(u i).val)) ≠ 0 := by
  obtain ⟨d,hd,h⟩ := coordinates (univ : Finset (Fin n)) he Unit
  refine ⟨d,hd,?_⟩
  intro C
  let good := {c : Box d → ℤ // c ≠ 0 ∧ ∀ v, (c v).natAbs ≤ C}
  have hf : Finite good := by
    let f (c : good) (u : Box d) : Fin (2*C+1) :=
      ⟨(c.val u + (C:ℤ)).toNat, by have := c.property.2 u; omega⟩
    apply Finite.of_injective f
    intro a b hab
    apply Subtype.ext
    funext u
    have e := congrArg Fin.val (congrFun hab u)
    change (a.val u + (C:ℤ)).toNat = (b.val u + (C:ℤ)).toNat at e
    have := a.property.2 u
    have := b.property.2 u
    omega
  letI := Fintype.ofFinite good
  choose w hw using fun c : good => select_entry c.val c.property.1
  choose S hS using fun c : good => h (fun _ u => (c.val u:ℚ))
    (fun u i => (u i).val) (w c) (fun u i _ => Nat.le_of_lt_succ (u i).isLt)
  refine ⟨univ.biUnion S,?_⟩
  intro x hx c hc hb
  let b : good := ⟨c,hc,hb⟩
  obtain ⟨j,hj,hj'⟩ := hS b x
    (fun i _ hi => hx i (mem_biUnion.mpr ⟨b,mem_univ _,hi⟩)) (fun _ => 1)
    (by simpa [mix] using hw b)
  exact ⟨j,fun i => hj i (mem_univ _),by simpa [mix,b] using hj'⟩

end Bounds.Ridout
