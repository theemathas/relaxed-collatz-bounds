import Bounds.LadderTaoCoeff

/-! The paired-digit argument with e additional trits of precision.
This follows the proof of LadderTaoCoeff and LadderTaoPair, with the
word length and the character modulus kept separate. -/

noncomputable section
namespace Bounds.Tao.ExtraCoeffs
open Finset
variable {e r : ℕ} {a k : ℤ}

def coeff (e : ℕ) (b r : ℕ) (k : ℤ) : ℂ :=
  (∑ w ∈ words b r, χ (e+r) ((i2 (e+r))^b*k*value w))/2^b

theorem coeff_eq (b : ℕ) (h : a ≡ k [ZMOD 3^(e+r)]) : coeff e b r a = coeff e b r k := by
  unfold coeff
  congr 1
  exact sum_congr rfl fun w _ => χ_eq ((h.mul_left _).mul_right _)

@[simp] theorem coeff_zero (k : ℤ) : coeff e 0 0 k = 1 := by
  simp [coeff,value,χ,Spread.phase_zero]

@[simp] theorem coeff_left (r : ℕ) (k : ℤ) : coeff e 0 (r+1) k = 0 := by simp [coeff]
@[simp] theorem coeff_right (b : ℕ) (k : ℤ) : coeff e (b+1) 0 k = 0 := by simp [coeff]

theorem coeff_step (b : ℕ) (h : 2*a ≡ k [ZMOD 3^(e+r+1)]) :
    coeff e (b+1) (r+1) k =
       (coeff e b (r+1) a + χ (e+r+1) a * coeff e b r a)/2 := by
  have ht : i2 (e+r+1)^(b+1)*k ≡ i2 (e+r+1)^b*a [ZMOD 3^(e+r+1)] := by
    have hh := h.symm.mul_left (i2 (e+r+1))
    rw [←mul_assoc] at hh
    rw [pow_succ (i2 (e+r+1)) b,mul_assoc]
    exact (show i2 (e+r+1)*k ≡ a [ZMOD 3^(e+r+1)] by
      simpa using hh.trans ((i2_inv _).mul_right a)).mul_left _
  unfold coeff
  rw [←Nat.add_assoc e r 1,sum_congr rfl (fun w _ => χ_eq (ht.mul_right (value w))),
    words_succ,sum_union (disjoint_succ ..),sum_image (inj_succ ..),
    ←mul_div_assoc,mul_sum]
  have hh (w) (hw : w ∈ words b r) :
      χ (e+r+1) (i2 (e+r+1)^b*a*value (insert b w)) =
      χ (e+r+1) a * χ (e+r) (i2 (e+r)^b*a*value w) := by
    rw [value_succ (mem_words.mp hw).1]
    push_cast
    exact hit b (e+r) a w
  rw [sum_congr rfl hh,pow_succ]
  ring


theorem coeff_pair (b : ℕ) (h : 4*a ≡ k [ZMOD 3^(e+r+2)]) :
    coeff e (b+2) (r+2) k =
      (coeff e b (r+2) a + χ (e+r+2) a*(χ (e+r+2) a+1)*coeff e b (r+1) a +
        χ (e+r+2) (2*a)*χ (e+r+1) a*coeff e b r a)/4 := by
  have h₁ : 2*(2*a) ≡ k [ZMOD 3^(e+r+2)] := by rwa [show 2*(2*a)=4*a by ring]
  have h₂ : χ (e+r+2) (2*a) = χ (e+r+2) a*χ (e+r+2) a := by rw [two_mul,χ_add]
  rw [coeff_step (e:=e) (r:=r+1) _ h₁,coeff_step b (Int.ModEq.refl (2*a)),
    coeff_step b (Int.ModEq.refl (2*a)),show e+(r+1)+1=e+r+2 by omega,h₂]
  ring

theorem norm_coeff_pair (b : ℕ) (h : 4*a ≡ k [ZMOD 3^(e+r+2)]) :
    ‖coeff e (b+2) (r+2) k‖ ≤
      (‖coeff e b (r+2) a‖ + 2*charge (e+r+2) k*‖coeff e b (r+1) a‖ +
        ‖coeff e b r a‖)/4 := by
  rw [coeff_pair b h,norm_div]
  norm_num only [Complex.norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (norm_add_le ..).trans
  apply le_trans (add_le_add_left (norm_add_le ..) _)
  rw [norm_mul,norm_mul,norm_χ,one_mul,norm_mul,norm_mul,norm_χ,norm_χ,one_mul,one_mul]
  exact add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_right (mixed h) (norm_nonneg _)) _) _

def mass (e : ℕ) (B r : ℕ) (k : ℤ) : ℝ := ∑ b ∈ range B, ‖coeff e b r k‖

theorem mass_nonneg (e : ℕ) (B r : ℕ) (k : ℤ) : 0 ≤ mass e B r k :=
  sum_nonneg (fun _ _ => norm_nonneg _)

theorem mass_mono {B B' : ℕ} (hb : B ≤ B') (r : ℕ) (k : ℤ) :
    mass e B r k ≤ mass e B' r k := by
  exact sum_le_sum_of_subset_of_nonneg (range_mono hb) fun _ _ _ => norm_nonneg _

theorem mass_bound (e : ℕ) (B r : ℕ) (k : ℤ) : mass e B r k ≤ 1 := by
  induction B generalizing r k with
  | zero => simp [mass]
  | succ B ih =>
    cases r with
    | zero => simp [mass,sum_range_succ']
    | succ r =>
      let a := i2 (e+r+1)*k
      have h : 2*a ≡ k [ZMOD 3^(e+r+1)] := by
        unfold a
        rw [←mul_assoc]
        simpa [mul_comm] using (i2_inv (e+r+1)).mul_right k
      apply le_trans _ (show (mass e B (r+1) a + mass e B r a)/2 ≤ 1 by
         linarith only [ih (r+1) a,ih r a])
      unfold mass
      rw [sum_range_succ',coeff_left,norm_zero,add_zero,←sum_add_distrib,div_eq_mul_inv,sum_mul]
      apply sum_le_sum
      intro b _
      rw [←div_eq_mul_inv,coeff_step _ h,norm_div]
      norm_num only [Complex.norm_ofNat]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      simpa only [norm_mul,norm_χ,one_mul] using norm_add_le
        (coeff e b (r+1) a) (χ (e+r+1) a * coeff e b r a)

theorem mass_step (B : ℕ) (h : 4*a ≡ k [ZMOD 3^(e+r+2)]) :
    mass e B (r+2) k ≤ (mass e B (r+2) a + 2*charge (e+r+2) k*mass e B (r+1) a +
      mass e B r a)/4 := by
  apply (mass_mono (Nat.le_add_right B 2) _ _).trans
  have hh : coeff e 1 (r+2) k = 0 := by
    have hc : 2*(2*a) ≡ k [ZMOD 3^(e+r+2)] := by rwa [show 2*(2*a)=4*a by ring]
    rw [coeff_step (e:=e) (r:=r+1) 0 hc,coeff_left,coeff_left]
    ring
  unfold mass
  rw [sum_range_succ',coeff_left,norm_zero,add_zero,sum_range_succ',hh,norm_zero,add_zero,
    mul_sum,←sum_add_distrib,←sum_add_distrib,div_eq_mul_inv,sum_mul]
  exact sum_le_sum fun b _ => by rw [←div_eq_mul_inv]; exact norm_coeff_pair b h

end Bounds.Tao.ExtraCoeffs
