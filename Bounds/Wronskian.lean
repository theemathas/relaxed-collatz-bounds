import Bounds.WronskianSum
import Mathlib.Tactic.GCongr

/-! A dyadic lower bound for one coefficient of a product or a
Wronskian. The latter only uses disjointness of the supports. -/

noncomputable section
namespace Bounds
open Polynomial Finset

namespace Peak

theorem big (n : ℕ) : 2*(2*(n:ℝ)+1)^2 ≤ 2^(10*(n+1)) := by
  have h : 2*(n:ℝ)+1 ≤ 2^(2*n+1) := by exact_mod_cast (Nat.lt_two_pow_self (n:=2*n+1)).le
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h 2) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [←pow_mul,←pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem energy {n r : ℕ} (hr : r ≤ 2*(n+1)) {a b c : ℝ}
    (hc : 0 ≤ c)
    (h₁ : 1/2 ≤ a*((2:ℝ)^(10*(n+1)))^(r*n))
    (h₂ : 1/2 ≤ b*((2:ℝ)^(10*(n+1)))^(r*n))
    (h₃ : a*b ≤ 2*c) :
    1 ≤ 2^(1000*(n+1)^4)*c := by
  let D := ((2:ℝ)^(10*(n+1)))^(r*n)
  have hi : 1 ≤ 8*D^2*c := by
    change 1/2 ≤ a*D at h₁
    change 1/2 ≤ b*D at h₂
    linarith only [mul_le_mul h₁ h₂ (by norm_num) (by positivity),
      mul_le_mul_of_nonneg_right h₃ (sq_nonneg D)]
  apply hi.trans
  apply mul_le_mul_of_nonneg_right _ hc
  unfold D
  rw [show (8:ℝ)=2^3 by norm_num,←pow_mul,←pow_mul,←pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  calc
    _ ≤ 3+10*(n+1)*(2*(n+1)*n*2) := by gcongr
    _ ≤ 1000*(n+1)^4 := by
      nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^4)]

theorem bound (n : ℕ) (f g : ℂ[X]) (w : ℕ × ℕ → ℂ)
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (hF : ∃ i, 1/2 ≤ ‖f.coeff i‖) (hG : ∃ j, 1/2 ≤ ‖g.coeff j‖)
    (hw : ∀ p, p.1+p.2 ≤ 2*n → ‖w p‖ ≤ 2*(n:ℝ)+1)
    (hw' : ∀ i j, f.coeff i ≠ 0 → g.coeff j ≠ 0 → 1 ≤ ‖w (i,j)‖) :
    ∃ i j, f.coeff i ≠ 0 ∧ g.coeff j ≠ 0 ∧
      1 ≤ (2:ℝ)^(1000*(n+1)^4)*‖conv w f g (i+j)‖ := by
  have hQ : 1 ≤ (2:ℝ)^(10*(n+1)) := one_le_pow₀ (by norm_num)
  obtain ⟨r,i,hr,hi⟩ := dominant n hQ f
  obtain ⟨j,hj⟩ := top n (2^(10*(n+1))) r g
  have ha := hi.toTop.lower hQ hf hF
  have hb := hj.lower hQ hg hG
  have h₁ : f.coeff i ≠ 0 := by
    intro h
    rw [h,norm_zero,zero_mul] at ha
    norm_num at ha
  have h₂ : g.coeff j ≠ 0 := by
    intro h
    rw [h,norm_zero,zero_mul] at hb
    norm_num at hb
  refine ⟨i,j,h₁,h₂,energy hr (norm_nonneg _) ha hb ?_⟩
  apply main_pair hQ (big n) hf hg hi hj _ (hw' i j h₁ h₂)
  intro p hp
  have := mem_antidiagonal.mp hp
  have := hi.bound
  have := hj.bound
  exact hw p (by omega)

end Peak

theorem product_bound (n : ℕ) (f g : Polynomial ℂ)
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (hF : ∃ i, 1/2 ≤ ‖f.coeff i‖) (hG : ∃ j, 1/2 ≤ ‖g.coeff j‖) :
    ∃ k, 1 ≤ (2:ℝ)^(1000*(n+1)^4)*‖(f*g).coeff k‖ := by
  obtain ⟨i,j,_,_,h⟩ := Peak.bound n f g (fun _ => 1) hf hg hF hG
    (fun _ _ => by rw [norm_one]; linarith only [Nat.cast_nonneg (α:=ℝ) n])
    (fun _ _ _ _ => (norm_one).ge)
  exact ⟨i+j,by simpa only [Peak.conv,one_mul,coeff_mul] using h⟩

namespace Peak

theorem weighted (f : ℂ[X]) (n : ℕ) :
    (X*derivative f).coeff n = f.coeff n*n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]

theorem wronskian (f g : ℂ[X]) (k : ℕ) :
    conv (fun p => p.2-(p.1:ℂ)) f g k =
      (X*(f*derivative g-derivative f*g)).coeff k := by
  rw [mul_sub,mul_left_comm X f,←mul_assoc X (derivative f),coeff_sub,coeff_mul,
    coeff_mul,←sum_sub_distrib]
  unfold conv
  refine sum_congr rfl (fun p _ => ?_)
  rw [weighted,weighted]
  ring

end Peak

theorem wronskian_bound (n : ℕ) (f g : Polynomial ℂ)
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (hsep : ∀ i j, f.coeff i ≠ 0 → g.coeff j ≠ 0 → i < j)
    (hF : ∃ i, 1/2 ≤ ‖f.coeff i‖) (hG : ∃ j, 1/2 ≤ ‖g.coeff j‖) :
    ∃ k, 1 ≤ (2:ℝ)^(1000*(n+1)^4)*‖(f*derivative g - derivative f*g).coeff k‖ := by
  have hw (p : ℕ × ℕ) (hp : p.1+p.2 ≤ 2*n) :
      ‖p.2-(p.1:ℂ)‖ ≤ 2*(n:ℝ)+1 := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_natCast,Complex.norm_natCast]
    exact_mod_cast (show p.2+p.1 ≤ 2*n+1 by omega)
  have hw' (i j : ℕ) (hi : f.coeff i ≠ 0) (hj : g.coeff j ≠ 0) :
      1 ≤ ‖j-(i:ℂ)‖ := by
    have h := hsep i j hi hj
    rw [←Nat.cast_sub h.le,Complex.norm_natCast]
    exact_mod_cast (show 1 ≤ j-i by omega)
  obtain ⟨i,j,hi,hj,h⟩ := Peak.bound n f g (fun p => p.2-(p.1:ℂ)) hf hg hF hG hw hw'
  have hs := hsep i j hi hj
  rw [Peak.wronskian,show i+j = (i+j-1)+1 by omega,coeff_X_mul] at h
  exact ⟨_,h⟩

end Bounds
