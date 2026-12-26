import Mathlib.Analysis.SpecialFunctions.Exp

/-! A simultaneous rational approximation argument. A strictly
positive combination of two small errors cannot be a nonzero
integer. A lower bound on one error also rules out zero. -/

noncomputable section
namespace Bounds.Entropy.Logs

variable {D L m v : ℕ} {U V A B θ : ℝ}

private lemma bound_top (hD : D ≤ 2^(140*m+6000))
    (hL : A+B ≤ 2^L) (hA : 0 ≤ A) (hB : 1 ≤ B) (hm : L+6002 ≤ 3*m)
    (hU : U*2^(13*(11*m)) ≤ 1) (hV : V*2^(13*(11*m)) ≤ 1) :
    (D:ℝ) * (A*U+B*V) ≤ 1/4 := by
  have hp : 0 ≤ B := zero_le_one.trans hB
  have hx : (A*U+B*V) * 2^(13*(11*m)) ≤ 2^L := by
    linarith only [mul_le_mul_of_nonneg_left hU hA,
      mul_le_mul_of_nonneg_left hV hp,hL]
  have hd : (D:ℝ) ≤ 2^(140*m+6000) := by exact_mod_cast hD
  have hq := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) D)
  rw [←mul_assoc] at hq
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(13*(11*m)) by positivity)
  refine hq.trans ((mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_)
  rw [←pow_add]
  have h₀ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 140*m+6000+L+2 ≤ 13*(11*m) by omega)
  rw [pow_add] at h₀
  rw [show (2:ℝ)^2 = 4 by norm_num] at h₀
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr h₀ |>.trans_eq (by ring)

private lemma bound_bottom (hD : 0 < D) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hU : 0 ≤ U) (hV : 1 ≤ V*2^(24*(11*m)+4)) :
    1 ≤ (D:ℝ)*(A*U+B*V)*2^(24*(11*m)+4) := by
  rw [mul_assoc,add_mul,mul_assoc B]
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hD)
    ((one_le_mul_of_one_le_of_one_le hB hV).trans (le_add_of_nonneg_left (by positivity)))

private lemma small_term {c : ℤ} (hc : |c| ≤ 2^(27*(11*m))) (hD : D ≤ 2^(140*m+6000))
    (hv : 701*m+6005 ≤ v) (h : |θ| * 2^v ≤ 1) :
    |(D:ℝ)*c*θ| * 2^(24*(11*m)+4) ≤ 1/2 := by
  have hc' : |(c:ℝ)| ≤ 2^(27*(11*m)) := by exact_mod_cast hc
  have hd : (D:ℝ) ≤ 2^(140*m+6000) := by exact_mod_cast hD
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul hd hc' (abs_nonneg _) (by positivity)) (abs_nonneg _)) (by positivity)).trans ?_
  have h₀ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 140*m+6000+27*(11*m)+(24*(11*m)+4)+1 ≤ v by omega)
  rw [pow_succ,pow_add,pow_add] at h₀
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h₀ (abs_nonneg θ)).trans h)
  ac_rfl

private lemma distinct {q r : ℝ} {z : ℤ} {n : ℕ} (h : q = r+z)
    (hu : q ≤ 1/4) (hl : 1 ≤ q*2^n) (hr : |r| *2^n ≤ 1/2) : False := by
  have h₀ : 0 < q := pos_of_mul_pos_left (zero_lt_one.trans_le hl) (by positivity)
  have h₁ := (le_mul_of_one_le_right (abs_nonneg r)
    (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n := n))).trans hr
  obtain ⟨hl',hr'⟩ := abs_le.mp h₁
  have hz : |(z:ℝ)| < 1 :=
    abs_lt.mpr ⟨by linarith only [h,h₀,hr'],by linarith only [h,hu,hl']⟩
  have hz' : |z| < 1 := by exact_mod_cast hz
  rw [abs_lt] at hz'
  rw [show z = 0 by omega, Int.cast_zero,add_zero] at h
  rw [h] at hl
  linarith only [hl,hr,mul_le_mul_of_nonneg_right (le_abs_self r)
    (show (0:ℝ) ≤ 2^n by positivity)]

theorem obstruction {c z : ℤ}
    (hD : 0 < D) (hd : D ≤ 2^(140*m+6000)) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hL : A+B ≤ 2^L) (hm : L+6002 ≤ 3*m) (hv : 701*m+6005 ≤ v)
    (hU : 0 ≤ U) (hU' : U*2^(13*(11*m)) ≤ 1)
    (hV : 1 ≤ V*2^(24*(11*m)+4)) (hV' : V*2^(13*(11*m)) ≤ 1)
    (hc : |c| ≤ 2^(27*(11*m)))
    (he : (D:ℝ)*(A*U+B*V) = (D:ℝ)*c*θ+z) : 1 < |θ| * 2^v := by
  by_contra! h
  exact distinct he (bound_top hd hL hA hB hm hU' hV')
    (bound_bottom hD hA hB hU hV) (small_term hc hd hv h)

end Bounds.Entropy.Logs
