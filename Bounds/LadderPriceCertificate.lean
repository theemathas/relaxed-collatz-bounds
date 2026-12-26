import Bounds.LadderPriceSound
import Bounds.PriceTilt
import Bounds.DensityRare

/-!
# A two-sided variational characterization of the priced up rate

Every strict lower bound below the speed is surpassed by a rational
bound from the finite verifier or by zero. Each strict upper bound
is improved by an explicit finite mean. The lower completeness proof
uses the exponential lower tail theorem.
-/

namespace Bounds.Price.Certificate
open Density Real Finset Filter

open Speed (ind mass_two)

variable {p : ℝ} {z c : ℚ} {B C H W j w : ℕ}

/-- A tail estimate on arbitrarily many bits holds on any complete
dyadic interval covering the required halving horizon. -/
private theorem under_full (hz : 0 ≤ (z:ℝ)) (hj : j ≤ w) {y : ℝ}
    (h : ∀ᶠ D : ℕ in atTop, mass (2^D) (Under z p j) ≤ (2:ℝ)^D * y) :
    mass (2^w) (Under z p j) ≤ (2:ℝ)^w * y := by
  obtain ⟨D,hD,hw⟩ := (h.and (eventually_ge_atTop w)).exists
  have he (x : ℕ) : ind (Under z p j) (x%2^w) = ind (Under z p j) x := by
    have eq := A_modEq z hz ((show x%2^w ≡ x [MOD 2^w] from Nat.mod_mod _ _).of_dvd
      (pow_dvd_pow 2 hj))
    simp only [ind,Under,eq]
  rw [mass_two] at hD ⊢
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hw
  rw [avg_large k _ he] at hD
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hD (by positivity)) (by positivity)

private theorem window_full (hz : 0 ≤ (z:ℝ)) {t : ℝ} (ht : 0 < t) (hw : 0 < w)
    (h : ∀ j ≥ H, ∀ᶠ D : ℕ in atTop,
      mass (2^D) (Under z p j) ≤ (2:ℝ)^D * exp (-t*j)) :
    mass (2^w) (Window z p H w) ≤ 2*w*((2:ℝ)^w * exp (-t*H)) := by
  let P := fun j x => H ≤ j ∧ j ≤ w ∧ Under z p j x
  have h₁ (j : ℕ) (_hj : j < w+1) : mass (2^w) (P j) ≤ (2:ℝ)^w*exp (-t*H) := by
    by_cases hj : H ≤ j ∧ j ≤ w
    swap
    · rw [mass_zero (fun _ _ hx => hj ⟨hx.1,hx.2.1⟩)]
      positivity
    have hr := under_full hz hj.2 (h j hj.1)
    refine (mass_mono le_rfl (fun _ _ hx => hx.2.2)).trans (hr.trans ?_)
    exact mul_le_mul_of_nonneg_left
      (exp_monotone (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hj.1) (by linarith))) (by positivity)
  refine (mass_bind P ?_ h₁).trans ?_
  · rintro _ _ ⟨j,hj,hj',hp⟩
    exact ⟨j,Nat.lt_succ_of_le hj',hj,hj',hp⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show w+1 ≤ 2*w by omega))
      (by positivity)

/-- For a fixed rational tilt above the reciprocal speed every
sufficiently large block length succeeds. -/
theorem accepts (hz : 0 ≤ (z:ℝ)) (hc : 2 ≤ (c:ℝ)) (hC : 2*(c:ℝ)*(1+z) ≤ C)
    (hB : 3 ≤ B) (hq : 1/(c:ℝ) < μ z) :
    ∀ᶠ H : ℕ in atTop, check z c B C H = true := by
  let W := width B C
  let k := cost B (W+C)
  have hw : 0 < W := by unfold W width; omega
  obtain ⟨t,ht,h⟩ := under_bound hz (one_div_pos.mpr (by linarith : (0:ℝ) < c)) hq
  obtain ⟨a,ha⟩ := eventually_atTop.mp h
  have hs := poly_exp 3 (show (0:ℝ) < 4*W*2^k by positivity) ht
  filter_upwards [eventually_ge_atTop a, eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually hs] with H hH hpos hb
  apply (check_iff hz).mpr
  refine ⟨hc,hC,hB,hpos,?_⟩
  have hw' := window_full (H:=H) hz ht (Nat.mul_pos hw hpos) (fun j hj => ha j (hH.trans hj))
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ 2*(H:ℝ)*H)) (by positivity : 0 ≤ (2:ℝ)^k)).trans ?_
  rw [neg_mul,exp_neg]
  push_cast
  field_simp
  rw [show width B C = W by rfl, mul_comm (H:ℝ) t]
  linarith only [mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ 2^(W*H) by positivity)]

/-- Any nonnegative strict lower bound is improved by a successful
certificate consisting entirely of a rational and three naturals. -/
theorem lower_iff (hz : 0 ≤ (z:ℝ)) (hp : 0 ≤ p) :
    p < μ z ↔ ∃ c : ℚ, ∃ B C H : ℕ,
      check z c B C H = true ∧ p < (lower c B:ℝ) := by
  constructor
  swap
  · rintro ⟨c,B,C,H,h,h'⟩
    exact h'.trans_le (sound hz h)
  intro h
  obtain ⟨q,hpq,hq⟩ := exists_rat_btwn h
  have h₀ : (0:ℝ) < q := hp.trans_lt hpq
  let c : ℚ := 1/q
  have ce : (c:ℝ) = 1/(q:ℝ) := by simp [c]
  have hc : 2 ≤ (c:ℝ) := by
    rw [ce]
    exact (le_div_iff₀ h₀).mpr (by linarith [μ_half z hz])
  have hc' : 1/(c:ℝ) = q := by rw [ce,one_div,one_div,inv_inv]
  have hd : 0 < 1-(c:ℝ)*p := sub_pos.mpr (by
    rw [ce,one_div,← div_eq_inv_mul]
    exact (div_lt_one h₀).mpr hpq)
  obtain ⟨B,hB⟩ := exists_nat_gt (max 2 (2/(1-(c:ℝ)*p)))
  obtain ⟨hB,hB'⟩ := max_lt_iff.mp hB
  have hb : 3 ≤ B := by exact_mod_cast (show 2 < B by exact_mod_cast hB)
  obtain ⟨C,hC⟩ := exists_nat_gt (2*(c:ℝ)*(1+z))
  obtain ⟨H,ht⟩ := (accepts hz hc hC.le hb (hc'.trans_lt hq)).exists
  refine ⟨c,B,C,H,ht,?_⟩
  unfold lower
  push_cast
  apply (lt_div_iff₀ (show (0:ℝ) < B*c from
    mul_pos (by linarith) (by linarith))).mpr
  linarith only [(div_lt_iff₀ hd).mp hB']

end Bounds.Price.Certificate
