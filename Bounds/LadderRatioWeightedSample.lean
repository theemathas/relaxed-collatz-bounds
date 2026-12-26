import Bounds.LadderRatioSample
import Bounds.LadderRatioWeightedFactor

/-!
# Weighted extraction using the sample scale

Keep the common multiplier T in the tiny-value estimate and
retain the logarithmic, rather than linear, cost of the number
of coefficients in the Mahler bound.
-/

namespace Bounds.Ratio.Weighted
open Polynomial Finset

private theorem mass_bound {p : ℤ[X]} {K Q U : ℕ} (hp : Small p (Q-2))
    (hd : p.natDegree ≤ K) (hU : K+1 ≤ 2^U) :
    mass p ≤ 2^(U+Q) := by
  refine (mahlerMeasure_le_sum_norm_coeff _).trans ?_
  rw [Polynomial.sum_over_range' _ (by simp) (K+1) (by
    rw [natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int]
    omega)]
  calc
    _ ≤ ∑ _i ∈ range (K+1), (2:ℝ)^Q := by
      refine sum_le_sum (fun i _ => ?_)
      rw [coeff_map,Int.coe_castRingHom]
      change ‖(p.coeff i:ℂ)‖ ≤ (2:ℝ)^Q
      exact_mod_cast (hp i).trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le Q 2))
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,pow_add]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hU) (by positivity)

private theorem score_le {p : ℤ[X]} {F d H R M : ℕ} {x : ℚ}
    (hp : p.natDegree ≤ R) (hm : mass p ≤ 2^M)
    (he : 20*(F+2*d)*R+20*d*M ≤ H) :
    score F d x p ≤ ((2:ℚ)^H * |eval x (rat p)| : ℚ) := by
  unfold score
  push_cast
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.mul_le_mul_left (20*(F+2*d)) hp))
      (pow_le_pow_left₀ (mahlerMeasure_nonneg _) hm (20*d))
      (pow_nonneg (mahlerMeasure_nonneg _) _) (by positivity)).trans ?_
  rw [← pow_mul, ← pow_add, Nat.mul_comm M]
  exact pow_le_pow_right₀ (by norm_num) he

/-- Use the same global caps F,d for every T. The short and long
pigeonhole relations can be chosen with budgets R,Q depending on T. -/
theorem extract {N A H K R P Q F d U a : ℕ} {r : ℚ} {T : ℕ}
    (hr : 1 ≤ r) (hr' : r ≤ 3) (hT : 1 ≤ T) (hT' : T ≤ 2^(2*A))
    (hK : 2*K+2 ≤ N) (hd : R ≤ K) (hN : N ≤ A)
    (hP : 10*A ≤ P*R) (hQ : 10*A ≤ Q*K) (hQ' : Q ≤ P)
    (hH : P + 3*N + 2 ≤ H) (hU : K+1 ≤ 2^U)
    (hR : R ≤ d) (hF : d+(U+Q) ≤ F) (ha : 2^a ≤ T)
    (hc : 20*(F+2*d)*R+20*d*(U+Q)+(2*K+Q+N) < H+a)
    (hW : ∀ i : Fin N, ∃ y : ℤ, 2^H * |(T:ℚ)*r^i.val - (y:ℚ)| ≤ 1) :
    ∃ q, Hit F d r q := by
  obtain ⟨p,B,W,hp,hdeg,hpB,hB,hdB,hQB,small_factor,hap,hpr⟩ :=
    common_polynomial hr hr' hT hT' hK hd hN hP hQ hQ' hH hW
  have hM := (mass_mono hB hpB).trans (mass_bound hQB hdB hU)
  apply hit hp _ (hdeg.trans hR) hM hF
  let b := 20*(F+2*d)*R+20*d*(U+Q)
  refine (score_le hdeg hM (show 20*(F+2*d)*R+20*d*(U+Q) ≤ b from le_rfl)).trans_lt ?_
  have hb : (2:ℚ)^b * |eval r (rat p)| < 1 := by
    have h₁ := hap.bound (p:=p) (j:=0) (by omega) (small_factor p hpB)
    rw [pow_zero,one_mul,hpr,sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h₁
    have h₂ : 2^(H+a)*|eval r (rat p)| ≤ 2^(2*K+Q+N) := by
      rw [pow_add,mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (abs_nonneg _)) (by positivity)) h₁
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℚ) ≤ 2^(H+a))
    rw [mul_one,mul_left_comm]
    refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_lt ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ (by norm_num) hc
  exact_mod_cast hb

end Bounds.Ratio.Weighted
