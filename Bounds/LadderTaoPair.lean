import Bounds.LadderTaoCoeff

/-!
# Identities for the paired binary digits

Two internal mixed choices have identical continuation, and the
difference in their additive offsets is one quarter of the current unit.
-/

noncomputable section
namespace Bounds.Tao
open Finset

variable {r : ℕ} {a k : ℤ}

theorem coeff_pair (b : ℕ) (h : 4*a ≡ k [ZMOD 3^(r+2)]) :
    coeff (b+2) (r+2) k =
      (coeff b (r+2) a + χ (r+2) a*(χ (r+2) a+1)*coeff b (r+1) a +
        χ (r+2) (2*a)*χ (r+1) a*coeff b r a)/4 := by
  have h₁ : 2*(2*a) ≡ k [ZMOD 3^(r+2)] := by rwa [show 2*(2*a)=4*a by ring]
  have h₂ : χ (r+2) (2*a) = χ (r+2) a*χ (r+2) a := by rw [two_mul,χ_add]
  rw [coeff_step _ h₁,coeff_step b (Int.ModEq.refl (2*a)),
    coeff_step b (Int.ModEq.refl (2*a)),h₂]
  ring

theorem norm_coeff_pair (b : ℕ) (h : 4*a ≡ k [ZMOD 3^(r+2)]) :
    ‖coeff (b+2) (r+2) k‖ ≤
      (‖coeff b (r+2) a‖ + 2*charge (r+2) k*‖coeff b (r+1) a‖ +
        ‖coeff b r a‖)/4 := by
  rw [coeff_pair b h,norm_div]
  norm_num only [Complex.norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (norm_add_le ..).trans
  apply le_trans (add_le_add_left (norm_add_le ..) _)
  rw [norm_mul,norm_mul,norm_χ,one_mul,norm_mul,norm_mul,norm_χ,norm_χ,one_mul,one_mul]
  exact add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_right (mixed h) (norm_nonneg _)) _) _

def mass (B r : ℕ) (k : ℤ) : ℝ := ∑ b ∈ range B, ‖coeff b r k‖

theorem mass_nonneg (B r : ℕ) (k : ℤ) : 0 ≤ mass B r k :=
  sum_nonneg (fun _ _ => norm_nonneg _)

theorem mass_mono {B B' : ℕ} (hb : B ≤ B') (r : ℕ) (k : ℤ) :
    mass B r k ≤ mass B' r k := by
  exact sum_le_sum_of_subset_of_nonneg (range_mono hb) fun _ _ _ => norm_nonneg _

theorem mass_bound (B r : ℕ) (k : ℤ) : mass B r k ≤ 1 := by
  induction B generalizing r k with
  | zero => simp [mass]
  | succ B ih =>
    cases r with
    | zero => simp [mass,sum_range_succ']
    | succ r =>
      let a := i2 (r+1)*k
      have h : 2*a ≡ k [ZMOD 3^(r+1)] := by
        unfold a
        rw [←mul_assoc]
        simpa [mul_comm] using (i2_inv (r+1)).mul_right k
      apply le_trans _ (show (mass B (r+1) a + mass B r a)/2 ≤ 1 by
         linarith only [ih (r+1) a,ih r a])
      unfold mass
      rw [sum_range_succ',coeff_left,norm_zero,add_zero,←sum_add_distrib,div_eq_mul_inv,sum_mul]
      apply sum_le_sum
      intro b _
      rw [←div_eq_mul_inv,coeff_step _ h,norm_div]
      norm_num only [Complex.norm_ofNat]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      simpa only [norm_mul,norm_χ,one_mul] using norm_add_le
        (coeff b (r+1) a) (χ (r+1) a * coeff b r a)

theorem mass_step (B : ℕ) (h : 4*a ≡ k [ZMOD 3^(r+2)]) :
    mass B (r+2) k ≤ (mass B (r+2) a + 2*charge (r+2) k*mass B (r+1) a +
      mass B r a)/4 := by
  apply (mass_mono (Nat.le_add_right B 2) _ _).trans
  have hh : coeff 1 (r+2) k = 0 := by
    have hc : 2*(2*a) ≡ k [ZMOD 3^(r+2)] := by rwa [show 2*(2*a)=4*a by ring]
    rw [coeff_step 0 hc,coeff_left,coeff_left]
    ring
  unfold mass
  rw [sum_range_succ',coeff_left,norm_zero,add_zero,sum_range_succ',hh,norm_zero,add_zero,
    mul_sum,←sum_add_distrib,←sum_add_distrib,div_eq_mul_inv,sum_mul]
  exact sum_le_sum fun b _ => by rw [←div_eq_mul_inv]; exact norm_coeff_pair b h

end Bounds.Tao
