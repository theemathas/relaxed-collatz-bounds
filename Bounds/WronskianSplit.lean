import Bounds.Wronskian
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Splitting a polynomial across a coefficient gap. Small residuals
for a short first-order differential operator then pass to each part. -/

noncomputable section
namespace Bounds.Wronskian
open Polynomial Finset

variable {n k a b u j w : ℕ} {F P Q f g : ℂ[X]} {M R : ℝ}

def low (F : ℂ[X]) (j : ℕ) := ∑ i ∈ range j, monomial i (F.coeff i)

def high (F : ℂ[X]) (j : ℕ) := F-low F j

theorem low_coeff (F : ℂ[X]) (j i : ℕ) :
    (low F j).coeff i = if i < j then F.coeff i else 0 := by
  simp [low,finset_sum_coeff,coeff_monomial]

theorem high_coeff (F : ℂ[X]) (j i : ℕ) :
    (high F j).coeff i = if i < j then 0 else F.coeff i := by
  rw [high,coeff_sub,low_coeff]
  split <;> simp

theorem low_degree (hF : F.natDegree ≤ n) (j : ℕ) : (low F j).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [low_coeff,coeff_eq_zero_of_natDegree_lt (hF.trans_lt hi)]
  simp

theorem high_degree (hF : F.natDegree ≤ n) (j : ℕ) : (high F j).natDegree ≤ n :=
  (natDegree_sub_le ..).trans (max_le hF (low_degree hF j))

def op (P Q F : ℂ[X]) := P*derivative F-Q*F

theorem sub (P Q F G : ℂ[X]) : op P Q (F-G) = op P Q F-op P Q G := by
  unfold op
  rw [map_sub]
  ring

theorem compact {f g : ℂ[X]} (h : 2^u*‖f.coeff k‖ ≤ M) (h' : 2^u*‖g.coeff k‖ ≤ M) :
    (2:ℝ)^u*‖(f-g).coeff k‖ ≤ 2*M := by
  rw [coeff_sub]
  have ht := mul_le_mul_of_nonneg_left (norm_sub_le (f.coeff k) (g.coeff k))
    (show 0 ≤ (2:ℝ)^u by positivity)
  linarith only [h,h',ht]

theorem convolution (hr : 0 ≤ R) (hk : (k:ℝ)+1 ≤ M)
    (h : ∀ a b, a+b = k → (2:ℝ)^u*‖f.coeff a*g.coeff b‖ ≤ R) :
    (2:ℝ)^u*‖(f*g).coeff k‖ ≤ M*R := by
  rw [coeff_mul]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ (2:ℝ)^u)).trans
  rw [mul_sum]
  have ht := sum_le_sum (s:=antidiagonal k) (fun p hp => h p.1 p.2 (mem_antidiagonal.mp hp))
  apply ht.trans
  rw [sum_const,nsmul_eq_mul,Nat.card_antidiagonal,Nat.cast_succ]
  exact mul_le_mul_of_nonneg_right hk hr

theorem small_low (hgap : ∀ i < j, j ≤ i+w+1 → (2:ℝ)^u*‖F.coeff i‖ ≤ 1)
    (hi : j ≤ k+w+1) : (2:ℝ)^u*‖(low F j).coeff k‖ ≤ 1 := by
  rw [low_coeff]
  split
  · exact hgap _ (by assumption) hi
  simp

theorem high_vanishes (P Q F : ℂ[X]) (hk : k+1 < j) :
    (op P Q (high F j)).coeff k = 0 := by
  rw [op,coeff_sub,coeff_mul,coeff_mul]
  apply sub_eq_zero.mpr
  refine sum_congr rfl (fun p hp => ?_)
  have := mem_antidiagonal.mp hp
  rw [coeff_derivative,high_coeff,high_coeff,
    if_pos (by omega),if_pos (by omega),zero_mul,mul_zero,mul_zero]

theorem low_only (hM : 2 ≤ M) (hP : P.natDegree ≤ w) (hQ : Q.natDegree ≤ w)
    (hp : ∀ i, ‖P.coeff i‖ ≤ M) (hq : ∀ i, ‖Q.coeff i‖ ≤ M)
    (hgap : ∀ i < j, j ≤ i+w+1 → (2:ℝ)^u*‖F.coeff i‖ ≤ 1)
    (hk : (k:ℝ)+1 ≤ M) (hj : j ≤ k+1) :
    (2:ℝ)^u*‖(op P Q (low F j)).coeff k‖ ≤ M^4 := by
  have hm : 0 < M := by linarith only [hM]
  have h₁ : (2:ℝ)^u*‖(P*derivative (low F j)).coeff k‖ ≤ M*M^2 := by
    apply convolution (by positivity) hk
    intro a b h
    by_cases ha : w < a
    · rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt ha),zero_mul,norm_zero,mul_zero]
      positivity
    rw [coeff_derivative,norm_mul,norm_mul,←Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ]
    have h' : (b:ℝ)+1 ≤ M := (add_le_add_left (by exact_mod_cast
      (show b ≤ k by omega)) _).trans hk
    have ht := mul_le_mul_of_nonneg_left (small_low hgap (k:=b+1) (by omega))
      (show 0 ≤ ‖P.coeff a‖*((b:ℝ)+1) by positivity)
    linarith only [ht,mul_le_mul (hp a) h' (by positivity) hm.le]
  have h₂ : (2:ℝ)^u*‖(Q*low F j).coeff k‖ ≤ M*M^2 := by
    apply convolution (by positivity) hk
    intro a b h
    by_cases ha : w < a
    · rw [coeff_eq_zero_of_natDegree_lt (hQ.trans_lt ha),zero_mul,norm_zero,mul_zero]
      positivity
    rw [norm_mul]
    have ht := mul_le_mul_of_nonneg_left (small_low hgap (k:=b) (by omega)) (norm_nonneg (Q.coeff a))
    linarith only [ht,hq a,mul_nonneg hm.le (show 0 ≤ M-1 by linarith)]
  apply (compact h₁ h₂).trans
  linarith only [mul_le_mul_of_nonneg_right hM (pow_nonneg hm.le 3)]

theorem split_op (hM : 2 ≤ M) (hP : P.natDegree ≤ w) (hQ : Q.natDegree ≤ w)
    (hp : ∀ i, ‖P.coeff i‖ ≤ M) (hq : ∀ i, ‖Q.coeff i‖ ≤ M)
    (hgap : ∀ i < j, j ≤ i+w+1 → (2:ℝ)^u*‖F.coeff i‖ ≤ 1)
    (hres : ∀ i, (2:ℝ)^u*‖(op P Q F).coeff i‖ ≤ 1) (hk : (k:ℝ)+1 ≤ M) :
    (2:ℝ)^u*‖(op P Q (low F j)).coeff k‖ ≤ M^5 ∧
    (2:ℝ)^u*‖(op P Q (high F j)).coeff k‖ ≤ M^5 := by
  have hm : 1 ≤ M := by linarith
  have h₁ := (hres k).trans (one_le_pow₀ hm (n:=4))
  have he : op P Q (high F j) = op P Q F-op P Q (low F j) := sub ..
  have h₂ : (2:ℝ)^u*‖(op P Q (low F j)).coeff k‖ ≤ M^4 := by
    by_cases hj : j ≤ k+1
    · exact low_only hM hP hQ hp hq hgap hk hj
    have h₀ := high_vanishes P Q F (lt_of_not_ge hj)
    rw [he,coeff_sub,sub_eq_zero] at h₀
    rwa [←h₀]
  refine ⟨h₂.trans (pow_le_pow_right₀ hm (by decide)),?_⟩
  rw [he]
  apply (compact h₁ h₂).trans
  rw [show M^5 = M*M^4 by ring]
  exact mul_le_mul_of_nonneg_right hM (by positivity)

end Bounds.Wronskian
