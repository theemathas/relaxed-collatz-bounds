import Bounds.LadderRatioSampleRead

/-! Pass a common rational recurrence to a primitive integer divisor. -/

namespace Bounds.Ratio
open Polynomial

private theorem rat_content (p : ℤ[X]) :
    rat p = C (p.content:ℚ) * rat p.primPart := by
  have h := congrArg (fun q : ℤ[X] => rat q) p.eq_C_content_mul_primPart
  simpa only [rat,Polynomial.map_mul,map_C,Int.coe_castRingHom] using h

private theorem content_unit {p : ℤ[X]} (hp : p ≠ 0) :
    IsUnit (C (p.content : ℚ)) := by
  have h : (p.content:ℚ) ≠ 0 :=
    by exact_mod_cast (show p.content ≠ 0 by simpa [content_eq_zero_iff] using hp)
  exact (isUnit_iff_ne_zero.mpr h).map C

private theorem rat_dvd {p q : ℤ[X]} (hq : q ≠ 0) (hp : p.IsPrimitive)
    (hdiv : rat p ∣ rat q) : p ∣ q := by
  apply (hp.dvd_primPart_iff_dvd hq).mp
  apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hp q.isPrimitive_primPart).mpr
  rw [rat_content q] at hdiv
  exact (content_unit hq).dvd_mul_left.mp hdiv

theorem primitive_read {W : ℕ → ℤ} {A B : ℤ[X]} {g : ℚ[X]}
    (hA : A ≠ 0) (hB : B ≠ 0)
    (hg : g ≠ 0) (ha : g ∣ rat A) (hb : g ∣ rat B) (hread : readAt W 0 g = 0) :
    ∃ p : ℤ[X], p ≠ 0 ∧ p ∣ A ∧ p ∣ B ∧ readAt W 0 (rat p) = 0 := by
  let n := IsLocalization.integerNormalization (nonZeroDivisors ℤ) g
  have hn : n ≠ 0 := mt IsFractionRing.integerNormalization_eq_zero_iff.mp hg
  obtain ⟨⟨b,hb'⟩,he⟩ :=
    IsLocalization.integerNormalization_map_to_map (nonZeroDivisors ℤ) g
  rw [Subtype.coe_mk,Algebra.smul_def,Polynomial.algebraMap_apply] at he
  change rat n = C (b:ℚ)*g at he

  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb'
  have hu : IsUnit (C (b:ℚ)) :=
    (isUnit_iff_ne_zero.mpr (show (b:ℚ) ≠ 0 by exact_mod_cast hb0)).map C
  have hpg : rat n.primPart ∣ g := by
    apply hu.dvd_mul_left.mp
    rw [← he, rat_content n]
    exact dvd_mul_left _ _
  refine ⟨n.primPart,n.isPrimitive_primPart.ne_zero,
    rat_dvd hA n.isPrimitive_primPart (hpg.trans ha),
    rat_dvd hB n.isPrimitive_primPart (hpg.trans hb),?_⟩
  rw [rat_content n] at he
  have h := congrArg (readAt W 0) he
  rw [readAt_C_mul, readAt_C_mul,hread,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by
    exact_mod_cast (show n.content ≠ 0 by simpa [content_eq_zero_iff] using hn))

end Bounds.Ratio
