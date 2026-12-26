import Bounds.EntropyGeomApprox
import Bounds.LiftTest

/-! A centered characteristic-function estimate on the truncated geometric clock. -/
noncomputable section
namespace Bounds.Resample
open Real Filter Finset Tao Complex

namespace Geometric

private def root (t : ℝ) := Complex.exp (t*I)

private def phase (t : ℝ) (d s : ℕ) : ℂ :=
  Complex.exp (((t*((s:ℝ)-2*d):ℝ):ℂ)*I)

private def term (t : ℝ) (d s : ℕ) : ℂ := (prob d s:ℂ)*phase t d s

private theorem root_norm (t : ℝ) : ‖root t‖ = 1 := norm_exp_ofReal_mul_I t

private theorem term_norm (t : ℝ) (d s : ℕ) : ‖term t d s‖ = prob d s := by
  rw [term,norm_mul,phase,norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (prob_nn ..),mul_one]

private theorem recurrence (d s : ℕ) :
    prob (d+1) (s+1) = (prob (d+1) s + prob d s)/2 := by
  unfold prob
  rw [words_succ,card_union_of_disjoint (disjoint_succ s d),
    card_image_of_injOn (inj_succ s d),pow_succ,Nat.cast_add]
  ring

private theorem split (t : ℝ) (d s : ℕ) :
    term t (d+1) (s+1) =
      root t/2 * term t (d+1) s + (root t)⁻¹/2 * term t d s := by
  have h₁ : root t * phase t (d+1) s = phase t (d+1) (s+1) := by
    unfold root phase
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  have h₂ : (root t)⁻¹ * phase t d s = phase t (d+1) (s+1) := by
    unfold root phase
    rw [←Complex.exp_neg,←Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold term
  rw [recurrence,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_ofNat]
  linear_combination -(prob (d+1) s:ℂ)/2*h₁ - (prob d s:ℂ)/2*h₂

private theorem residual (t : ℝ) (m d : ℕ) :
    ‖(∑ s ∈ range (m+1), term t d s) - γ (root t)^d‖ ≤
      1-∑ s ∈ range (m+1), prob d s := by
  induction m generalizing d with
  | zero =>
    cases d with
    | zero => simp [term,phase,prob]
    | succ d =>
      simpa [term,prob,norm_pow] using
        pow_le_one₀ (norm_nonneg _) (γ_le (root_norm t)) (n:=d+1)
  | succ m ih =>
    cases d with
    | zero => simp [sum_range_succ',term,phase,prob]
    | succ d =>
      have ha : γ (root t)^(d+1) =
          root t/2*γ (root t)^(d+1) + (root t)⁻¹/2*γ (root t)^d := by
        rw [pow_succ]
        linear_combination (γ (root t)^d) * γ_shift (root_norm t)
      have h₁ : term t (d+1) 0=0 := by simp [term,prob]
      have h₂ : prob (d+1) 0=0 := by simp [prob]
      rw [sum_range_succ' _ (m+1),sum_range_succ' _ (m+1),h₁,h₂,add_zero,add_zero]
      simp only [split,recurrence,sum_add_distrib,←mul_sum]
      conv_rhs => simp only [div_eq_mul_inv,←sum_mul,sum_add_distrib]
      rw [ha,add_sub_add_comm,←mul_sub,←mul_sub]
      apply (norm_add_le ..).trans
      simp only [norm_mul,norm_div,norm_inv,root_norm,inv_one,Complex.norm_ofNat]
      linarith only [ih d,ih (d+1)]

private theorem truncate (t : ℝ) (d : ℕ) (S : Finset ℕ) (h : S ⊆ range (3*d+1)) :
    ‖(∑ s ∈ S, term t d s) - γ (root t)^d‖ ≤
      1-∑ s ∈ S, prob d s := by
  have ht := residual t (3*d) d
  rw [←sum_sdiff h,←sum_sdiff h] at ht
  have he : ‖∑ s ∈ range (3*d+1) \ S, term t d s‖ ≤
      ∑ s ∈ range (3*d+1) \ S, prob d s := by
    simpa only [term_norm] using norm_sum_le (range (3*d+1) \ S) (term t d)
  rw [add_sub_assoc] at ht
  have hm := norm_sub_norm_le ((∑ s ∈ S, term t d s) - γ (root t)^d)
    (-(∑ s ∈ range (3*d+1) \ S, term t d s))
  rw [norm_neg,sub_neg_eq_add,add_comm (_-_) _] at hm
  linarith only [ht,he,hm]

end Geometric
open Geometric

theorem geometric_fourier {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ d : ℕ in atTop, ∀ t : ℝ, |t|≤1 →
      ‖(∑ s ∈ good d ε, (prob d s:ℂ)*Complex.exp (((t*((s:ℝ)-2*d):ℝ):ℂ)*Complex.I))
        - (Real.exp (-(t^2)*d):ℂ)‖ ≤ 10*d*|t|^3 + 1/(d:ℝ)^5 := by
  filter_upwards [clock_tail 5 hε] with d hd t ht
  rw [zpow_neg,zpow_natCast] at hd
  have a : 1-∑ s ∈ good d ε, prob d s ≤ 1/(d:ℝ)^5 := by
    rw [one_div]
    change 1-((d:ℝ)^5)⁻¹ ≤ ∑ s ∈ good d ε, prob d s at hd
    linarith only [hd]
  have b : ‖(Real.exp (-(t^2)):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hc := (power (γ_le (root_norm t)) b d).trans
    (mul_le_mul_of_nonneg_left (γ_taylor ht) (Nat.cast_nonneg (α:=ℝ) d))
  have hr := (truncate t d (good d ε) ((filter_subset _ _).trans (range_mono (Nat.le_succ _)))).trans a
  rw [mul_comm (-(t^2)) _,Real.exp_nat_mul,Complex.ofReal_pow,add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (γ (root t)^d) _).trans
    (add_le_add hr (hc.trans (by ring_nf;exact le_rfl)))

#print axioms geometric_fourier
end Bounds.Resample
