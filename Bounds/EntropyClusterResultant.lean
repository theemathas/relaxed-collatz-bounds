import Bounds.RatioFactor
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.Taylor

/-! The first nonzero coefficient of the resultant against a translate.
All differences of unequal roots occur with both multiplicities. -/

noncomputable section
namespace Bounds.Entropy
open Polynomial
open scoped Classical

private def trailNorm : ℂ[X] →* ℝ where
  toFun p := ‖p.trailingCoeff‖
  map_one' := by simp [trailingCoeff_eq_coeff_zero]
  map_mul' := by intros; simp [trailingCoeff_mul]

def delta (a b : ℂ) : ℝ := if a = b then 1 else ‖a-b‖

lemma delta_pos (a b : ℂ) : 0 < delta a b := by
  unfold delta
  split
  · exact one_pos
  · exact norm_pos_iff.mpr (sub_ne_zero.mpr (by assumption))

private lemma trail_const (a : ℂ) : trailNorm (C a) = ‖a‖ := by
  by_cases h : a = 0
  · simp [h,trailNorm]
  change ‖(C a).trailingCoeff‖ = _
  rw [trailingCoeff_eq_coeff_zero (by simpa using h), coeff_C_zero]

private lemma trail_dif (a b : ℂ) : trailNorm (C a + X - C b) = delta a b := by
  change ‖(C a + X - C b).trailingCoeff‖ = _
  unfold delta
  split
  · subst b
    rw [add_comm,add_sub_cancel_right]
    simp [trailingCoeff,natTrailingDegree_X]
  · rename_i h
    rw [trailingCoeff_eq_coeff_zero (by simp [sub_ne_zero.mpr h])]
    simp

private lemma trail_int (b : ℤ[X]) (h : 0 < trailNorm (b.map (Int.castRingHom ℂ))) :
    1 ≤ trailNorm (b.map (Int.castRingHom ℂ)) := by
  unfold trailNorm trailingCoeff at *
  simp only [MonoidHom.coe_mk, OneHom.coe_mk,coeff_map, Int.coe_castRingHom] at *
  generalize (b.map (Int.castRingHom ℂ)).natTrailingDegree = n at *
  have hn : b.coeff n ≠ 0 := by intro e; simp [e] at h
  exact_mod_cast Int.one_le_abs hn

def arcProd (s : Multiset ℂ) : ℝ :=
  (s.map fun a => (s.map fun b => delta a b).prod).prod

lemma arcProd_pos (s : Multiset ℂ) : 0 < arcProd s := by
  apply Multiset.prod_pos
  intro x hx
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
  apply Multiset.prod_pos
  intro y hy
  obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hy
  exact delta_pos a b

private def shiftedResultant {R : Type} [CommRing R] (b : R[X]) : R[X] :=
  resultant (b.map (C : R →+* R[X])) (taylor X (b.map C)) b.natDegree b.natDegree

private lemma resultant_cast (b : ℤ[X]) :
    shiftedResultant (b.map (Int.castRingHom ℂ)) =
      (shiftedResultant b).map (Int.castRingHom ℂ) := by
  let f := Int.castRingHom ℂ
  let g := Polynomial.mapRingHom f
  have h₁ : g.comp (C : ℤ →+* ℤ[X]) = (C : ℂ →+* ℂ[X]).comp f := by
    ext i
    simp [g]
  have h₂ : (b.map (C : ℤ →+* ℤ[X])).map g = (b.map f).map C := by
    rw [Polynomial.map_map,Polynomial.map_map,h₁]
  have h₃ : g X = X := by change Polynomial.map f X = X; rw [map_X]
  unfold shiftedResultant
  rw [natDegree_map_eq_of_injective f.injective_int]
  change _ = g _
  rw [← resultant_map_map, map_taylor, h₂, h₃]

private lemma arc_resultant (b : ℂ[X]) :
    trailNorm (shiftedResultant b) =
      ‖b.leadingCoeff‖^(2*b.natDegree) * arcProd b.roots := by
  have hs := IsAlgClosed.splits b
  have hd := natDegree_map_eq_of_injective (f := (C : ℂ →+* ℂ[X])) C_injective b
  have ht := resultant_eq_prod_eval (b.map C) (taylor X (b.map C)) b.natDegree
    (by rw [natDegree_taylor,hd]) (hs.map C)
  rw [hd,hs.roots_map,leadingCoeff_map_of_injective C_injective] at ht
  unfold shiftedResultant arcProd
  rw [ht, map_mul,map_pow,trail_const,map_multiset_prod]
  simp only [Multiset.map_map,Function.comp_apply,taylor_eval,
    (hs.map C).eval_eq_prod_roots, hs.roots_map, leadingCoeff_map_of_injective C_injective,
    map_mul,trail_const,map_multiset_prod,trail_dif]
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    ← hs.natDegree_eq_card_roots, ← mul_assoc, ← pow_add, two_mul]

/-- A product bound for all ordered pairs of numerically distinct
roots. Equal roots contribute 1, so no separability is required. -/
theorem resultant_lower {b : ℤ[X]} (hb : b ≠ 0) :
    let f := b.map (Int.castRingHom ℂ)
    1 ≤ ‖f.leadingCoeff‖^(2*f.natDegree) * arcProd f.roots := by
  intro f
  have hf : f ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).mpr hb
  rw [← arc_resultant, resultant_cast]
  apply trail_int
  rw [← resultant_cast, arc_resultant]
  exact mul_pos (pow_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hf)) _) (arcProd_pos _)

end Bounds.Entropy
