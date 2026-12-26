import Bounds.LadderRatioWeighted

/-!
# Descending a weighted test through factorization

The cost in the tiny-value test is multiplicative before conversion
from Mahler measure to coefficient height. Thus one factor inherits
the required estimate with a cost adapted to that factor's size.
-/

namespace Bounds.Ratio.Weighted
open Polynomial

noncomputable abbrev mass (p : ℤ[X]) : ℝ := (p.map (Int.castRingHom ℂ)).mahlerMeasure

noncomputable def score (F d : ℕ) (x : ℚ) (p : ℤ[X]) : ℝ :=
  2^(20*(F+2*d)*p.natDegree) * mass p ^ (20*d) * |((eval x (rat p):ℚ):ℝ)|

variable {p q : ℤ[X]} {F d H : ℕ} {x : ℚ}

theorem mass_mono (hp : p ≠ 0) (hq : q ∣ p) : mass q ≤ mass p := by
  obtain ⟨s,rfl⟩ := hq
  have hs := one_le_mahlerMeasure_of_ne_zero (right_ne_zero_of_mul hp)
  unfold mass
  rw [Polynomial.map_mul, mahlerMeasure_mul]
  exact le_mul_of_one_le_right (mahlerMeasure_nonneg _) hs

private theorem score_mul (F d : ℕ) (x : ℚ) (hp : p ≠ 0) (hq : q ≠ 0) :
    score F d x (p*q) = score F d x p * score F d x q := by
  unfold score mass rat
  rw [natDegree_mul hp hq, mul_add,pow_add, Polynomial.map_mul,mahlerMeasure_mul,
    mul_pow,Polynomial.map_mul,eval_mul,Rat.cast_mul,abs_mul]
  ring

private theorem score_constant (F d : ℕ) (x : ℚ) (hp : p ≠ 0) (hd : p.natDegree = 0) :
    1 ≤ score F d x p := by
  unfold score
  refine one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (one_le_mahlerMeasure_of_ne_zero hp))) ?_
  obtain ⟨a,rfl⟩ := natDegree_eq_zero.mp hd
  have ha : a ≠ 0 := fun h => hp (by simp [h])
  simp [rat]
  exact_mod_cast Int.one_le_abs ha

private theorem score_factor (hp : p ≠ 0) (hs : score F d x p < 1) :
    ∃ q : ℤ[X], q ∣ p ∧ Irreducible (rat q) ∧
      0 < q.natDegree ∧ score F d x q < 1 := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ p hu =>
    obtain ⟨c,_,hc⟩ := Polynomial.isUnit_iff.mp hu
    exact False.elim (hs.not_ge (score_constant _ _ _ hp (by rw [← hc]; simp)))
  | h₃ b a _ ha hb =>
    have ha' := left_ne_zero_of_mul hp
    have hb' := right_ne_zero_of_mul hp
    rw [score_mul _ _ _ ha' hb'] at hs
    by_cases h : score F d x b < 1
    · obtain ⟨q,hq,h⟩ := hb hb' h
      exact ⟨q,dvd_mul_of_dvd_right hq a,h⟩
    have h' : score F d x a < 1 := by
      by_contra! hn
      exact hs.not_ge (one_le_mul_of_one_le_of_one_le hn (le_of_not_gt h))
    have hd : a.natDegree ≠ 0 := fun he => h'.not_ge (score_constant _ _ _ ha' he)
    exact ⟨a,dvd_mul_right _ _,(IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (ha.irreducible.isPrimitive hd)).mp ha.irreducible, Nat.pos_of_ne_zero hd, h'⟩

private theorem small (h : mass p ≤ 2^H) : Small p (p.natDegree+H) := by
  intro i
  have ht : ‖(p.map (Int.castRingHom ℂ)).coeff i‖ ≤ (2:ℝ)^(p.natDegree+H) := by
    refine (norm_coeff_le_choose_mul_mahlerMeasure _ _).trans ?_
    rw [pow_add, natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int]
    exact mul_le_mul (by exact_mod_cast Nat.choose_le_two_pow _ i) h
      (mahlerMeasure_nonneg _) (by positivity)
  rw [coeff_map, Int.coe_castRingHom] at ht
  change ‖(p.coeff i : ℂ)‖ ≤ (2:ℝ)^(p.natDegree+H) at ht
  exact_mod_cast ht

private theorem approx_height (hp : p ≠ 0) (h : mass p ≤ 2^H) :
    ∃ j ≤ H, Small p (p.natDegree+j) ∧ (2:ℝ)^j ≤ 2*mass p := by
  classical
  have h₀ : ∃ j : ℕ, mass p ≤ 2^j := ⟨H,h⟩
  let j := Nat.find h₀
  refine ⟨j,Nat.find_min' h₀ h,small (Nat.find_spec h₀),?_⟩
  by_cases hj : j = 0
  · change (2:ℝ)^j ≤ 2*mass p
    rw [hj,pow_zero]
    linarith [show 1 ≤ mass p from one_le_mahlerMeasure_of_ne_zero hp]
  have h₁ : (2:ℝ)^(j-1) < mass p :=
    lt_of_not_ge (Nat.find_min h₀ (show j-1 < j by omega))
  change (2:ℝ)^j ≤ 2*mass p
  rw [show j = j-1+1 by omega, pow_succ']
  exact mul_le_mul_of_nonneg_left h₁.le (by norm_num)

private theorem score_tiny {j : ℕ} (hd : 0 < p.natDegree) (hj : (2:ℝ)^j ≤ 2*mass p)
    (hs : score F d x p < 1) :
    (2:ℚ)^cost F d p.natDegree (p.natDegree+j) * |eval x (rat p)| < 1 := by
  have hh : (2:ℝ)^cost F d p.natDegree (p.natDegree+j) ≤
      (2:ℝ)^(20*(F+2*d)*p.natDegree) * mass p^(20*d) := by
    let b := 20*(F+d)*p.natDegree
    have h₁ : cost F d p.natDegree (p.natDegree+j) = b + j*(20*d) := by
      unfold b cost
      ring
    rw [h₁,pow_add,pow_mul _ j]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj (20*d))
      (by positivity)).trans ?_
    rw [mul_pow,← mul_assoc,← pow_add]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (mahlerMeasure_nonneg _) _)
    apply pow_le_pow_right₀ (by norm_num)
    unfold b
    linarith [Nat.le_mul_of_pos_right d hd]
  have ht := (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans_lt hs
  exact_mod_cast ht

theorem hit (hp : p ≠ 0) (hs : score F d x p < 1)
    (hd : p.natDegree ≤ d) (hM : mass p ≤ 2^H) (hF : d+H ≤ F) :
    ∃ q, Hit F d x q := by
  obtain ⟨q,hq,hq',hq₀,hq₁⟩ := score_factor hp hs
  have hdq := (natDegree_le_of_dvd hq hp).trans hd
  have hq₂ : q ≠ 0 := by
    intro he
    simp [he] at hq₀
  obtain ⟨j,hj,hu,hc⟩ := approx_height hq₂ ((mass_mono hp hq).trans hM)
  exact ⟨q,hdq,q.natDegree+j,by omega,hu,hq',hq₀,le_rfl,score_tiny hq₀ hc hq₁⟩

end Bounds.Ratio.Weighted
