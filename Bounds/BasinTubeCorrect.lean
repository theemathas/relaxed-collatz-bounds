import Bounds.HorizonSteer
import Bounds.BasinMean

/-! Exact moderate increments after any prescribed low bits. -/
noncomputable section
namespace Bounds.BasinMean
open Density Real Filter

private theorem tube_point {i h d j t : ℕ} (ht : t ≤ count i h d j) :
    ∃ k ≤ h, count i k d j = t := by
  induction h with
  | zero =>
    have hz := count_bound i 0 d j
    exact ⟨0,le_rfl,by omega⟩
  | succ h ih =>
    by_cases hp : t ≤ count i h d j
    · obtain ⟨k,hk,he⟩ := ih hp
      exact ⟨k,by omega,he⟩
    have h₁ := count_bound (i+h) 1 (d+2^i*j) 0
    simp only [count,mul_zero,add_zero] at h₁
    refine ⟨h+1,le_rfl,?_⟩
    simp only [count,←Nat.add_assoc] at ht hp ⊢
    omega

private theorem tube_extend {i h d j k t : ℕ} (hk : k≤h) (ht : count i k d j = t) :
    ∃ x < 2^h, count i h d x = t := by
  obtain ⟨q,_,hw⟩ := Steer.flat (i+k) (d+2^i*j) (h-k)
  rw [Nat.add_assoc,Nat.add_sub_of_le hk] at hw
  have hl := best_mono (i:=i+k) (b:=i+h) (by omega)
    (d+2^i*j + 2^(i+k)*q)
  rw [best_shift] at hl
  have he := le_antisymm hw hl
  let m := j+2^k*q
  have hm : d+2^i*m = d+2^i*j+2^(i+k)*q := by unfold m; rw [pow_add]; ring
  have hs : best (i+h) (d+2^i*(m%2^h)) = best (i+h) (d+2^i*m) := by
    conv_rhs =>
      rw [←Nat.mod_add_div m (2^h),mul_add,←add_assoc,←mul_assoc (2^i) (2^h),←pow_add,best_shift]
  refine ⟨m%2^h,Nat.mod_lt _ (by positivity),?_⟩
  rw [count,hs,hm,he]
  exact ht

/-- Uniformly in the prefix, every sufficiently long extension admits any
prescribed optimal up count increment between zero and three fifths of its length. -/
theorem corrective : ∀ᶠ h : ℕ in Filter.atTop, ∀ i d : ℕ, ∀ t : ℕ, 5*t ≤ 3*h →
    ∃ j < 2^h, count i h d j = t := by
  obtain ⟨K,hK⟩ := Steer.narrow
  have hpos : 0 < 5*log 2 - 3*log 3 := by
    have hh := log_lt_log (show (0:ℝ)<3^3 by positivity) (by norm_num : (3:ℝ)^3 < 2^5)
    rw [log_pow,log_pow] at hh
    norm_num at hh
    linarith
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (5*log (2*(K:ℝ)+1)/(5*log 2-3*log 3)))] with h hh i d t ht
  obtain ⟨j,_,g⟩ := Steer.hard hK i d h
  have hr : 2^h ≤ 3^(count i h d j)*(2*K+1) := g h le_rfl
  have hp : t ≤ count i h d j := by
    have he : (2:ℝ)^h ≤ 3^(count i h d j)*(2*K+1:ℝ) := by exact_mod_cast hr
    have hl := log_le_log (by positivity) he
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hl
    have ht' : 5*(t:ℝ) ≤ 3*h := by exact_mod_cast ht
    have hu := (div_le_iff₀ hpos).mp hh
    have h₃ := log_pos (by norm_num : (1:ℝ)<3)
    by_contra! h'
    linarith only [hl,hu,mul_lt_mul_of_pos_right (Nat.cast_lt (α:=ℝ) |>.mpr h') h₃,
      mul_le_mul_of_nonneg_right ht' h₃.le]
  obtain ⟨k,hk,hk'⟩ := tube_point hp
  exact tube_extend hk hk'

#print axioms corrective
end Bounds.BasinMean
