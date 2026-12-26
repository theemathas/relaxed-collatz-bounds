import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Linarith

/-! Elementary height and small-value lemmas for the geometric sample argument. -/
namespace Bounds.Ratio
open Polynomial Finset

/-- Height in bits, inclusive. -/
def Small (p : ℤ[X]) (H : ℕ) : Prop := ∀ i, |p.coeff i| ≤ (2:ℤ)^H

noncomputable abbrev rat (p : ℤ[X]) := p.map (Int.castRingHom ℚ)

@[simp] theorem degree_rat (p : ℤ[X]) : (rat p).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int p

@[simp] theorem coeff_rat (p : ℤ[X]) (i : ℕ) : (rat p).coeff i = p.coeff i := by
  simp [rat]

theorem Small.cast {p : ℤ[X]} {H : ℕ} (h : Small p H) (i : ℕ) :
    |(rat p).coeff i| ≤ (2:ℚ)^H := by
  rw [coeff_rat]
  exact_mod_cast h i

private theorem measure {p : ℤ[X]} {K H : ℕ} (hd : p.natDegree < K) (hp : Small p H) :
    (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (2:ℝ)^(K+H) := by
  apply le_trans (mahlerMeasure_le_sum_norm_coeff _)
  rw [Polynomial.sum_over_range' _ (by simp) K (by
    rwa [natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int])]
  calc
    _ ≤ ∑ _i ∈ range K, (2:ℝ)^H := by
      apply sum_le_sum
      intro i _
      rw [coeff_map, Int.coe_castRingHom]
      change ‖(p.coeff i : ℂ)‖ ≤ (2:ℝ)^H
      exact_mod_cast hp i
    _ = (K:ℝ)*2^H := by simp
    _ ≤ _ := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast K.lt_two_pow_self.le) (by positivity)

/-- The divisor height only pays for the degree, irrespective of content. -/
theorem Small.factor {p q : ℤ[X]} {K H : ℕ} (hp : Small p H) (hn : p ≠ 0)
    (hd : p.natDegree < K) (hq : q ∣ p) : Small q (K+(K+H)) := by
  have hqd := (natDegree_le_of_dvd hq hn).trans hd.le
  obtain ⟨s, rfl⟩ := hq
  have hs : s ≠ 0 := right_ne_zero_of_mul hn
  let φ := Int.castRingHom ℂ
  have hM : (q.map φ).mahlerMeasure ≤ 2^(K+H) := by
    have h := measure hd hp
    rw [Polynomial.map_mul, mahlerMeasure_mul] at h
    exact (le_mul_of_one_le_right (mahlerMeasure_nonneg _)
      (one_le_mahlerMeasure_of_ne_zero hs)).trans h
  intro i
  have h : ‖(q.map φ).coeff i‖ ≤ (2:ℝ)^(K+(K+H)) := by
    apply le_trans (norm_coeff_le_choose_mul_mahlerMeasure i _)
    rw [pow_add _ K, natDegree_map_eq_of_injective φ.injective_int]
    apply mul_le_mul _ hM (mahlerMeasure_nonneg _) (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ i).trans (Nat.pow_le_pow_right (by decide) hqd)
  rw [coeff_map, show φ (q.coeff i) = (q.coeff i:ℂ) by rfl] at h
  exact_mod_cast h

private theorem constant_bound {p : ℤ[X]} (hn : p ≠ 0) (hd : p.natDegree = 0) (x : ℚ) :
    1 ≤ |eval x (rat p)| := by
  obtain ⟨a,rfl⟩ := natDegree_eq_zero.mp hd
  have ha : a ≠ 0 := fun e => hn (by simp [e])
  simp [rat]
  exact_mod_cast Int.one_le_abs ha

/-- Smallness of a product descends to a nonconstant irreducible. -/
theorem tiny_factor {p : ℤ[X]} {x R : ℚ} (hn : p ≠ 0) (hR : 1 ≤ R)
    (ht : R^p.natDegree * |eval x (rat p)| < 1) :
    ∃ q : ℤ[X], q ∣ p ∧ Irreducible (rat q) ∧ 0 < q.natDegree ∧
      R * |eval x (rat q)| < 1 := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ a ha =>
    have hd : a.natDegree = 0 := by
      obtain ⟨c,_,rfl⟩ := Polynomial.isUnit_iff.mp ha
      simp
    rw [hd, pow_zero, one_mul] at ht
    exact False.elim (ht.not_ge (constant_bound hn hd x))
  | h₃ b a _ ha hb =>
    have h0 : 0 ≤ R := by linarith
    have ha0 := left_ne_zero_of_mul hn
    have hb0 := right_ne_zero_of_mul hn
    rw [natDegree_mul ha0 hb0, pow_add, show rat (a*b) = rat a * rat b from
      Polynomial.map_mul _, eval_mul, abs_mul, mul_mul_mul_comm] at ht
    by_cases h : R^b.natDegree * |eval x (rat b)| < 1
    · obtain ⟨q,hq,H⟩ := hb hb0 h
      exact ⟨q,dvd_mul_of_dvd_right hq a,H⟩
    have ht' : R^a.natDegree * |eval x (rat a)| < 1 := by
      exact lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) (le_of_not_gt h)) ht
    have hd : a.natDegree ≠ 0 := by
      intro he
      rw [he, pow_zero, one_mul] at ht'
      exact ht'.not_ge (constant_bound ha0 he x)
    refine ⟨a, dvd_mul_right _ _, (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (ha.irreducible.isPrimitive hd)).mp ha.irreducible, Nat.pos_of_ne_zero hd, ?_⟩
    apply lt_of_le_of_lt _ ht'
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hR hd) (abs_nonneg _)

end Bounds.Ratio
