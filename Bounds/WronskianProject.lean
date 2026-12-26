import Bounds.WronskianSplit

/-! A single large gap in the support is incompatible with an
exponentially precise short first-order polynomial relation. -/

noncomputable section
namespace Bounds.Wronskian
open Polynomial

variable {n w u j k : ℕ} {F P Q f g : ℂ[X]} {M : ℝ}

def wedge (f g : ℂ[X]) := f*derivative g - derivative f*g

theorem wedge_degree (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    (wedge f g).natDegree ≤ 2*n := by
  have h₁ := natDegree_derivative_le f
  have h₂ := natDegree_derivative_le g
  apply (natDegree_sub_le ..).trans
  exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))

theorem separation (F : ℂ[X]) (j a b : ℕ)
    (h : (low F j).coeff a ≠ 0) (h' : (high F j).coeff b ≠ 0) : a < b := by
  rw [low_coeff] at h
  rw [high_coeff] at h'
  split at h <;> split at h' <;> first | contradiction | omega

def budget (n : ℕ) := 1000*(n+1)^4

theorem wedge_lower (hF : F.natDegree ≤ n)
    (hi : ∃ i < j, 1 ≤ ‖F.coeff i‖) (hj : 1 ≤ ‖F.coeff j‖) :
    ∃ k, 1 ≤ (2:ℝ)^(budget n)*‖(wedge (low F j) (high F j)).coeff k‖ := by
  obtain ⟨i,hij,h⟩ := hi
  apply wronskian_bound n _ _ (low_degree hF j) (high_degree hF j) (separation F j)
  · exact ⟨i,by rw [low_coeff,if_pos hij]; linarith only [h]⟩
  exact ⟨j,by rw [high_coeff,if_neg (lt_irrefl j)]; linarith only [hj]⟩

theorem multiplied_lower (hF : F.natDegree ≤ n) (hP : P.natDegree ≤ n)
    (hp : ∃ i, 1 ≤ ‖P.coeff i‖) (hi : ∃ i < j, 1 ≤ ‖F.coeff i‖) (hj : 1 ≤ ‖F.coeff j‖) :
    ∃ k, k ≤ 3*n ∧
      1 ≤ (2:ℝ)^(budget (2*n)+budget n)*‖(P*wedge (low F j) (high F j)).coeff k‖ := by
  let W := wedge (low F j) (high F j)
  let z := (2:ℂ)^(budget n)
  have hz : ‖z‖ = (2:ℝ)^(budget n) := by unfold z; rw [norm_pow]; norm_num
  have hw : W.natDegree ≤ 2*n := wedge_degree (low_degree hF j) (high_degree hF j)
  have hcw : (C z*W).natDegree ≤ 2*n := by
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    exact hw
  obtain ⟨i,h⟩ := hp
  obtain ⟨a,ha⟩ := wedge_lower hF hi hj
  have ha' : 1/2 ≤ ‖(C z * W).coeff a‖ := by
    rw [coeff_C_mul,norm_mul,hz]
    exact le_trans (by norm_num) ha
  obtain ⟨k,hk⟩ := product_bound (2*n) P (C z*W) (by omega) hcw
    ⟨i,by linarith only [h]⟩ ⟨a,ha'⟩
  rw [mul_left_comm,coeff_C_mul,norm_mul,hz,←mul_assoc,←pow_add] at hk
  refine ⟨k,?_,hk⟩
  by_contra! hc
  have hh : (P*W).natDegree < k := natDegree_mul_le.trans_lt (by omega)
  rw [coeff_eq_zero_of_natDegree_lt hh,norm_zero,mul_zero] at hk
  norm_num at hk

theorem identity (P Q f g : ℂ[X]) :
    P * wedge f g = f*op P Q g-g*op P Q f := by
  unfold wedge op
  ring

theorem join (hk : (k:ℝ)+1 ≤ M) (hM : 2 ≤ M)
    (hf : ∀ i, ‖f.coeff i‖ ≤ M)
    (hg : ∀ i : ℕ, (i:ℝ)+1 ≤ M → (2:ℝ)^u*‖g.coeff i‖ ≤ M^5) :
    (2:ℝ)^u*‖(f*g).coeff k‖ ≤ M^7 := by
  have hm : 0 < M := by linarith only [hM]
  rw [show M^7 = M*(M*M^5) by ring]
  apply convolution (by positivity) hk
  intro a b h
  rw [norm_mul,mul_left_comm]
  apply mul_le_mul (hf a) (hg b _) (by positivity) hm.le
  have h' : (b:ℝ) ≤ k := by exact_mod_cast (show b ≤ k by omega)
  linarith only [hk,h']

theorem multiplied_upper (hM : 2 ≤ M) (hf : ∀ i, ‖F.coeff i‖ ≤ M)
    (hP : P.natDegree ≤ w) (hQ : Q.natDegree ≤ w)
    (hp : ∀ i, ‖P.coeff i‖ ≤ M) (hq : ∀ i, ‖Q.coeff i‖ ≤ M)
    (hgap : ∀ i < j, j ≤ i+w+1 → (2:ℝ)^u*‖F.coeff i‖ ≤ 1)
    (hres : ∀ i, (2:ℝ)^u*‖(op P Q F).coeff i‖ ≤ 1)
    (hk : (k:ℝ)+1 ≤ M) :
    (2:ℝ)^u*‖(P*wedge (low F j) (high F j)).coeff k‖ ≤ M^8 := by
  have h := fun {i : ℕ} hin => split_op (k:=i) hM hP hQ hp hq hgap hres hin
  have h₁ : ∀ i, ‖(low F j).coeff i‖ ≤ M := by
    intro i
    rw [low_coeff]
    split
    · exact hf i
    rw [norm_zero]
    linarith only [hM]
  have h₂ : ∀ i, ‖(high F j).coeff i‖ ≤ M := by
    intro i
    rw [high_coeff]
    split
    · rw [norm_zero]; linarith only [hM]
    exact hf i
  rw [identity P Q]
  apply (compact (join hk hM h₁ (fun _ hi => (h hi).2))
    (join hk hM h₂ (fun _ hi => (h hi).1))).trans
  rw [show M^8 = M*M^7 by ring]
  exact mul_le_mul_of_nonneg_right hM (pow_nonneg (by linarith only [hM]) _)

set_option maxRecDepth 4096 in
theorem clash {z : ℝ} (_hz : 0 ≤ z)
    (h₁ : 1 ≤ (2:ℝ)^(budget (2*n)+budget n)*z)
    (h₂ : (2:ℝ)^u*z ≤ ((2:ℝ)^(5*(n+1)))^8)
    (hu : 10^6*(n+1)^5 ≤ u) : False := by
  have h : budget (2*n)+budget n + 5*(n+1)*8 < u := by
    apply lt_of_lt_of_le _ hu
    unfold budget
    linarith only [Nat.zero_le n,Nat.zero_le (n^2),Nat.zero_le (n^3),
      Nat.zero_le (n^4),Nat.zero_le (n^5)]
  have hp := pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) h
  rw [pow_add (2:ℝ) (budget (2*n)+budget n),pow_mul] at hp
  have ht := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (2:ℝ)^u by positivity)
  have hr := mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ (2:ℝ)^(budget (2*n)+budget n) by positivity)
  linarith only [hp,ht,hr]

theorem project {n w u j : ℕ} {F P Q : Polynomial ℂ}
    (hF : F.natDegree ≤ n) (hf : ∀ i, ‖F.coeff i‖ ≤ (2:ℝ)^(n+1))
    (hP : P.natDegree ≤ w) (hQ : Q.natDegree ≤ w) (hw : w ≤ n)
    (hp : ∀ i, ‖P.coeff i‖ ≤ (2:ℝ)^(5*(n+1)))
    (hq : ∀ i, ‖Q.coeff i‖ ≤ (2:ℝ)^(5*(n+1)))
    (hp₀ : ∃ i, 1 ≤ ‖P.coeff i‖)
    (hi : ∃ i < j, 1 ≤ ‖F.coeff i‖) (hj : 1 ≤ ‖F.coeff j‖)
    (hgap : ∀ i < j, j ≤ i+w+1 → (2:ℝ)^u * ‖F.coeff i‖ ≤ 1)
    (hres : ∀ i, (2:ℝ)^u * ‖(P*derivative F-Q*F).coeff i‖ ≤ 1)
    (hu : 10^6*(n+1)^5 ≤ u) : False := by
  let M := (2:ℝ)^(5*(n+1))
  have hM : 2 ≤ M := by
    unfold M
    exact le_self_pow₀ (by norm_num) (by omega)
  have h : ∀ i, ‖F.coeff i‖ ≤ M :=
    fun i => (hf i).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨k,hk,h₁⟩ := multiplied_lower hF (hP.trans hw) hp₀ hi hj
  have hk' : (k:ℝ)+1 ≤ M := by
    unfold M
    exact_mod_cast (Nat.lt_two_pow_self (n:=k+1)).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k+1 ≤ 5*(n+1)))
  exact clash (norm_nonneg _) h₁ (multiplied_upper hM h hP hQ hp hq hgap hres hk') hu

end Bounds.Wronskian
