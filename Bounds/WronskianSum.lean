import Bounds.WronskianPeak

/-! A quantitative lower bound for a weighted coefficient convolution.
Only the coefficient corresponding to the chosen maximizing pair
needs a lower bound on its multiplier. -/

noncomputable section
namespace Bounds.Peak
open Polynomial Finset

variable {n i j a b r : ℕ} {Q : ℝ} {f g : ℂ[X]}

theorem product_gap (hQ : 1 ≤ Q) (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (hi : Dominant n Q r f i) (hj : Top n Q r g j)
    (he : a+b = i+j) (ha : a ≠ i) :
    Q*(‖f.coeff a‖*‖g.coeff b‖) ≤ ‖f.coeff i‖*‖g.coeff j‖ := by
  by_cases h₁ : n < a
  · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt h₁),norm_zero,zero_mul,mul_zero]
    positivity
  by_cases h₂ : n < b
  · rw [coeff_eq_zero_of_natDegree_lt (hg.trans_lt h₂),norm_zero,mul_zero,mul_zero]
    positivity
  have hQ' : 0 < Q := zero_lt_one.trans_le hQ
  have h₃ := hi.bound
  have h₄ := hj.bound
  have hp := mul_le_mul (hi.gap a (by omega) ha) (hj.high b (by omega))
    (by unfold score; positivity) (by unfold score; positivity)
  have hq : Q^(r*(n-a))*Q^(r*(n-b)) = Q^(r*(n-i))*Q^(r*(n-j)) := by
    rw [←pow_add,←pow_add,←mul_add,←mul_add,show n-a+(n-b) = n-i+(n-j) by omega]
  apply le_of_mul_le_mul_right _ (show 0 < Q^(r*(n-a))*Q^(r*(n-b)) by positivity)
  unfold score at hp
  linarith only [hp,congrArg ((‖f.coeff i‖*‖g.coeff j‖)*·) hq]

def conv (w : ℕ × ℕ → ℂ) (f g : ℂ[X]) (k : ℕ) :=
  ∑ p ∈ antidiagonal k, w p*(f.coeff p.1*g.coeff p.2)

theorem residual {w : ℕ × ℕ → ℂ} (hQ : 1 ≤ Q)
    (hM : 2*(2*(n:ℝ)+1)^2 ≤ Q)
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (hi : Dominant n Q r f i) (hj : Top n Q r g j)
    (hw : ∀ p ∈ antidiagonal (i+j), ‖w p‖ ≤ 2*(n:ℝ)+1) :
    2*‖∑ p ∈ (antidiagonal (i+j)).erase (i,j), w p*(f.coeff p.1*g.coeff p.2)‖ ≤
      ‖f.coeff i‖*‖g.coeff j‖ := by
  let S := (antidiagonal (i+j)).erase (i,j)
  let A := ‖f.coeff i‖*‖g.coeff j‖
  let F (p : ℕ×ℕ) := w p*(f.coeff p.1*g.coeff p.2)
  have hA : 0 ≤ A := by unfold A; positivity
  have hQ' : 0 < Q := zero_lt_one.trans_le hQ
  have h₁ (p : ℕ×ℕ) (hp : p ∈ S) : Q*‖F p‖ ≤ (2*(n:ℝ)+1)*A := by
    obtain ⟨hn,hp⟩ := mem_erase.mp hp
    have he := mem_antidiagonal.mp hp
    have hh : p.1 ≠ i := by
      intro h
      apply hn
      exact Prod.ext h (by dsimp; omega)
    have h := product_gap hQ hf hg hi hj he hh
    unfold F
    rw [norm_mul,norm_mul,mul_left_comm]
    exact mul_le_mul (hw _ hp) h (by positivity) (by positivity)
  have h₂ : (S.card:ℝ) ≤ 2*n+1 := by
    have h := card_le_card (erase_subset (i,j) (antidiagonal (i+j)))
    rw [Nat.card_antidiagonal] at h
    unfold S
    exact_mod_cast (show #((antidiagonal (i+j)).erase (i,j)) ≤ 2*n+1 by
      have := hi.bound; have := hj.bound; omega)
  have h₃ : Q*‖∑ p ∈ S, F p‖ ≤ (2*(n:ℝ)+1)*((2*n+1)*A) := by
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hQ'.le).trans
    rw [mul_sum]
    apply (sum_le_sum h₁).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  apply le_of_mul_le_mul_left _ hQ'
  change Q*(2*‖∑ p ∈ S, F p‖) ≤ Q*A
  linarith only [h₃,mul_le_mul_of_nonneg_right hM hA]

theorem main_pair {w : ℕ × ℕ → ℂ} (hQ : 1 ≤ Q) (hM : 2*(2*(n:ℝ)+1)^2 ≤ Q)
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (hi : Dominant n Q r f i) (hj : Top n Q r g j)
    (hw : ∀ p ∈ antidiagonal (i+j), ‖w p‖ ≤ 2*(n:ℝ)+1) (hw' : 1 ≤ ‖w (i,j)‖) :
    ‖f.coeff i‖*‖g.coeff j‖ ≤ 2*‖conv w f g (i+j)‖ := by
  let S := antidiagonal (i+j)
  let F (p : ℕ×ℕ) := w p*(f.coeff p.1*g.coeff p.2)
  have h₁ : ‖f.coeff i‖*‖g.coeff j‖ ≤ ‖F (i,j)‖ := by
    unfold F
    rw [norm_mul,norm_mul]
    exact le_mul_of_one_le_left (by positivity) hw'
  have h₂ : 2*‖∑ p ∈ S.erase (i,j), F p‖ ≤ ‖f.coeff i‖*‖g.coeff j‖ :=
    residual hQ hM hf hg hi hj hw
  have h₃ := norm_le_insert (conv w f g (i+j)) (F (i,j))
  have he : conv w f g (i+j) = F (i,j)+∑ p ∈ S.erase (i,j), F p :=
    (add_sum_erase S F (mem_antidiagonal.mpr rfl)).symm
  rw [show conv w f g (i+j) - F (i,j) = ∑ p ∈ S.erase (i,j), F p by
    rw [he,add_sub_cancel_left]] at h₃
  linarith only [h₁,h₂,h₃]

end Bounds.Peak
