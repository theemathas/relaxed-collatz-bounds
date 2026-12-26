import Bounds.LadderRothBin
import Bounds.LadderRothLead
import Bounds.LadderRothWeights
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Data.Fintype.BigOperators

/-! Nonvanishing of the selected binomial jets. -/

noncomputable section
namespace Bounds.Roth
open Finset Matrix Module Submodule

variable {ι U E : Type} [Fintype ι] [Fintype U] {r : ℕ}
    [AddCommGroup E] [Module ℚ E] {c : U → E}

private theorem multi {u : Fin r → ι → ℕ} (hu : Function.Injective u) :
    ∃ j : Fin r → ι → ℕ, (∀ k i, j k i < r) ∧
      (Matrix.of (fun k a => bin (u a) (j k))).det ≠ 0 := by
  classical
  let f (j : ι → Fin r) := fun a => bin (u a) (fun i => (j i).val)
  let w := fun a => ((Fintype.equivFin (ι → Fin r)) a).val
  have hw : Function.Injective w := Fin.val_injective.comp (Fintype.equivFin _).injective
  have he : finrank ℚ (span ℚ (Set.range f)) = r := by
    unfold f
    rw [bin_span hu,finrank_top,finrank_pi,Fintype.card_fin]
  obtain ⟨p⟩ := pivot_rank f hw he
  exact ⟨fun k i => (p.pick k i).val,fun k i => (p.pick k i).isLt,rows_det p.independent⟩

private theorem single {v : Fin r → ℕ} (hv : Function.Injective v) :
    (Matrix.of (fun (k a : Fin r) => (Nat.choose (v a) k.val : ℚ))).det ≠ 0 := by
  let m (a : Fin r) (_ : Unit) := v a
  have hm : Function.Injective m := fun _ _ h => hv (congrFun h ())
  apply rows_det
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rw [← bin_span hm]
    apply span_mono
    rintro _ ⟨j,rfl⟩
    refine ⟨j (),?_⟩
    ext a
    simp [Matrix.row,bin,m]
  · rw [finrank_pi]

private theorem mon_weight (w m j : ι → ℕ) (t : ℚ) :
    mon m j (fun i => t^(w i)) = bin m j * t^(weight w m) := by
  simp only [mon,bin,weight,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,←pow_mul]

theorem Pivot.multi_jet {u : U → ι → ℕ} {w : ι → ℕ}
    (hu : Function.Injective u) (hw : Function.Injective (fun a => weight w (u a)))
    (p : Pivot c (fun a => weight w (u a)) r) :
    ∃ j : Fin r → ι → ℕ, (∀ k i, j k i < r) ∧
      ∃ x : ι → ℚ,
        (Matrix.of (fun k a => ∑ z, mon (u z) (j k) x * p.coeff z a)).det ≠ 0 := by
  obtain ⟨j,hj,hA⟩ := multi (hu.comp p.inj)
  obtain ⟨t,ht⟩ := p.detect hw (fun k z => bin (u z) (j k)) hA
  refine ⟨j,hj,fun i => t^(w i),?_⟩
  simpa only [mon_weight] using ht

theorem Pivot.single_jet {v : U → ℕ} (hv : Function.Injective v)
    (p : Pivot c v r) :
    ∃ y : ℚ, (Matrix.of (fun (k : Fin r) a =>
      ∑ z : U, (Nat.choose (v z) k.val : ℚ) * y^(v z) * p.coeff z a)).det ≠ 0 :=
  p.detect hv (fun k z => (Nat.choose (v z) k.val:ℚ)) (single (hv.comp p.inj))

end Bounds.Roth
