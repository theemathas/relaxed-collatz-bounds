import Bounds.LadderReturn

/-!
# Cutting at the next gain level

A segment ending at the first passage above a relative gain target
adds at most twice its own number of ups to the normalized intercept.
-/

noncomputable section
namespace Bounds.Rejoin
open RelaxedCollatz Density Speed Finset

variable {x y a b z i n k p j t : ℕ} {r ρ : ℚ}

theorem next_level (q : Runs x a b y) (hr : 0<r) (hs : r ≤ ρ)
    (hu : ρ ≤ r*ratio a b) :
    ∃ j k z l, j ≤ a ∧ k ≤ b ∧ Runs x j k z ∧ Runs z l (b-k) y ∧
      j+l=a ∧ ρ ≤ r*ratio j k ∧ r*ratio j k ≤ 2*ρ ∧
      r*ratio j k*z ≤ r*x+ρ*(2*j) := by
  rcases eq_or_lt_of_le hs with hh|hh
  · subst ρ
    refine ⟨0,0,x,a,by omega,by omega,.nil _,q,by omega,?_⟩
    simp only [ratio,pow_zero,div_one,mul_one,Nat.cast_zero,mul_zero,add_zero]
    exact ⟨le_rfl,by linarith,le_rfl⟩
  obtain ⟨e,q⟩ := trace_of_runs q
  have hp := hr.trans_le hs
  have hc {i j : ℕ} :
      ρ ≤ r*ratio i j ↔ slope i j ≤ (r:ℝ)/ρ := by
    rw [ratio,←mul_div_assoc,le_div_iff₀ (by positivity),Density.slope,
      div_le_div_iff₀ (by positivity) (by exact_mod_cast hp),mul_comm ((3:ℝ)^i)]
    norm_cast
  have ht : (r:ℝ)/ρ < 1 := by
    rw [div_lt_one (by exact_mod_cast hp)]
    exact_mod_cast hh
  obtain ⟨j,k,z,_,l,m,g,r₁,r₂,ha,hb,_,hl,hh⟩ :=
    q.first ht (hc.mp hu)
  refine ⟨j,k,z,l,by omega,by omega,r₁.path.runs,by rw [show b-k=m by omega];exact r₂.runs,
    ha.symm,hc.mpr hh,?_⟩
  have hv : r*ratio j k ≤ 2*ρ := by
    rw [Density.slope,←mul_div_assoc,div_lt_div_iff₀ (by exact_mod_cast hp)
      (by positivity),mul_right_comm] at hl
    rw [ratio,←mul_div_assoc,div_le_iff₀ (by positivity)]
    exact_mod_cast hl.le
  refine ⟨hv,?_⟩
  have hb : (z:ℚ) ≤ (3:ℚ)^j*x/2^k + j := by
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    rw [mul_div_right_comm]
    exact r₁.upper
  have he : r*ratio j k * ((3:ℚ)^j*x/2^k) = r*x := by
    rw [ratio]
    field_simp
  have hq := mul_le_mul_of_nonneg_left hb (mul_pos hr (ratio_pos j k)).le
  rw [mul_add,he] at hq
  linarith only [hq,mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℚ) j)]

theorem start_cap {K : ℕ} (h : (y:ℚ) ≤ 3^p*(value x (best i x) i+K)) :
    ratio p 0*y ≤ value x (best i x) i + K := by
  rw [ratio,pow_zero,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm _ (3^p:ℚ)]
  exact h

theorem lower_gate (r : Runs x (best i x+p) (i+k) y) :
    value x (best i x) i ≤ ratio p k*y := by
  have hv := mul_le_mul_of_nonneg_left (value_le r) (ratio_pos p k).le
  have he := rescale (x:=x) (Nat.le_add_right (best i x) p) (Nat.le_add_left k i)
  simp only [Nat.add_sub_cancel,Nat.add_sub_cancel_left] at he
  exact he.symm.trans_le hv

end Bounds.Rejoin
