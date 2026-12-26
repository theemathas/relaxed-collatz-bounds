import Bounds.Weighted
import Bounds.DensityMean

/-! Stop a descent attempt at any prescribed halving horizon, including
inside a long lifted loop or before a replacement would overshoot. -/
namespace Bounds.Horizon
open RelaxedCollatz Density

variable {x a b k H y i j z t : ℕ} {ρ d : ℚ}

def Enough (ρ : ℚ) : Prop :=
  ∀ i j : ℕ, i ≤ 26001000 → ρ ≤ (1/256) * ratio i j

theorem small : ∃ ρ : ℚ, 0 < ρ ∧ Enough ρ := by
  suffices h : ∀ M : ℕ, ∃ ρ : ℚ, 0 < ρ ∧
      ∀ i j : ℕ, i ≤ M → ρ ≤ (1/256) * ratio i j from h _
  intro M
  refine ⟨1/256 * (1/3^M),by positivity,fun i j hi => ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold ratio
  apply le_trans (b:=(1:ℚ)/3^i)
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hi)
  exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)

def Done (x H : ℕ) (ρ : ℚ) : Prop :=
  (∃ a y, Runs x a H y ∧ ρ ≤ ratio a H) ∨
    ∃ a b y, Runs x a b y ∧ b ≤ H ∧ 1 < ratio a b

theorem finish (h : Enough ρ) (p : Runs x a b y)
    (hl : 1/256 ≤ ratio a b) (hb : b ≤ H) (he : H ≤ b+26001000) :
    Done x H ρ := by
  obtain ⟨w,q⟩ := best_run (H-b) y
  have hh := h (best (H-b) y) (H-b) ((best_bound (H-b) y).trans (by omega))
  left
  rw [← Nat.add_sub_of_le hb]
  refine ⟨_,_,p.append q,?_⟩
  rw [ratio_append]
  exact hh.trans (mul_le_mul_of_nonneg_right hl (ratio_pos ..).le)

theorem quick (h : Enough ρ) (x : ℕ) (he : H ≤ 26001000) : Done x H ρ :=
  finish h (.nil x) (by norm_num [ratio]) (by omega) (by omega)

theorem loop (hy : 0 < y) (ht : y+1 = 2^k*t) : Loop y k t := by
  obtain ⟨hs,hl⟩ := Bool.and_eq_true_iff.mp loops_verified
  rcases lt_or_ge k 16 with hk|hk
  · exact smallLoops_sound hs ht hk
  · exact largeLoops_sound hl hy ht hk

theorem land (p : Runs x a b y) (hy : 0 < y) (hb : b ≤ H) (h : Enough ρ)
    (hr : 151/1000 ≤ ratio a b) :
    Done x H ρ ∨ ∃ i j z, Runs y i j z ∧ 52/1000 ≤ ratio i j ∧
      (y:ℚ)+1 = ratio i j * (z+1/2) ∧ b+j ≤ H := by
  obtain ⟨k,t,ht,ho⟩ := split_two (y+1) (by omega)
  by_cases hg : H ≤ b+k
  · have hd : y+1 = 2^(H-b)*(2^(k-(H-b))*t) := by
      rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (show H-b ≤ k by omega),ht]
    obtain ⟨i,z,q,_,hl,_⟩ := loop hy hd
    have he := h 0 0 (by decide)
    norm_num [ratio] at he
    left;left
    rw [←Nat.add_sub_of_le hb]
    refine ⟨_,_,p.append q,?_⟩
    rw [ratio_append]
    linarith only [he,mul_le_mul hr hl (by norm_num) (ratio_pos ..).le]
  right
  obtain ⟨i,z,p,_,hs,hz⟩ := loop hy ht
  have heven : z%2 = 0 := by
    have hh : (3^i*t)%2 = 1 := by rw [Nat.mul_mod,three_pow_odd,ho]
    omega
  have pd := Runs.down (Runs.nil (z/2))
  rw [show 2*(z/2) = z by omega] at pd
  have ht' : (y:ℚ)+1 = 2^k*t := by exact_mod_cast ht
  refine ⟨i,k+1,z/2,p.append pd,?_,?_,by omega⟩
  · have hr' : ratio i (k+1) = 2 * ratio i k := by
      unfold ratio
      rw [pow_succ']
      ring
    linarith
  · have hz' : (2:ℚ)*(z/2:ℕ)+1 = 3^i*t := by
      exact_mod_cast (show 2*(z/2)+1 = 3^i*t by omega)
    rw [ht',ratio,pow_succ]
    field_simp
    linear_combination -hz'

end Bounds.Horizon
