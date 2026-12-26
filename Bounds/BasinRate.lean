import Bounds.BasinDensity
import Bounds.BasinPrecision

/-!
# Uniform inverse-logarithmic-power convergence

Twelve more bits of the logarithmic size pay for one contraction.
The threshold need not depend on the predicate.
-/
noncomputable section
namespace Bounds.Basin
open Real Density Filter

def bits (B k : ℕ) := 2^(B+12*k)

theorem bits_succ (B k : ℕ) : bits B (k+1) = 4096*bits B k := by
  unfold bits
  rw [show B+12*(k+1) = 12+(B+12*k) by omega,pow_add]
  rfl

theorem bits_lb (B k : ℕ) : B+12*k < bits B k := Nat.lt_two_pow_self

private theorem param (B k : ℕ) (hb : 4000000 ≤ B) :
    let S := bits B k
    let K := 2^(235*(k/100+1+7)+1500002)
    2*K ≤ S ∧ 400*K^2 ≤ S ∧ 10000 ≤ contraction^k*(S:ℝ) := by
  dsimp only
  constructor
  · rw [←pow_succ']
    apply Nat.pow_le_pow_right (by decide)
    omega
  constructor
  · rw [←pow_mul]
    apply le_trans (Nat.mul_le_mul_right _ (by decide : 400 ≤ 2^9))
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  have hh : (10000:ℝ)*2^k ≤ bits B k := by
    have hs : 10000*2^k ≤ bits B k := by
      apply le_trans (Nat.mul_le_mul_right _ (by decide : 10000 ≤ 2^14))
      rw [←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      omega
    exact_mod_cast hs
  have hp := mul_le_mul_of_nonneg_right (rough k)
    (Nat.cast_nonneg (α:=ℝ) (bits B k))
  apply le_trans _ hp
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  exact hh

theorem stable_scale :
    ∃ B : ℕ, 4000000 ≤ B ∧ ∀ k : ℕ, Flat (2^bits B k) (contraction^k) := by
  obtain ⟨C,_,hC⟩ := globalize
  obtain ⟨D,hD⟩ := eventually_atTop.1 ready_large
  let B := C+D+4000000
  have hb : 4000000 ≤ B := by unfold B;omega
  refine ⟨B,hb,?_⟩
  intro k
  induction k with
  | zero =>
    intro M N _ _ P _
    rw [pow_zero]
    exact (freq_le P M).trans (le_add_of_nonneg_left (freq_nn ..))
  | succ k ih =>
    let S := bits B k
    let R := 2^bits B (k+1)
    let H := contraction^k
    have hs : C+D+4000000+12*k < S := bits_lb B k
    obtain ⟨hk,hk',hl⟩ := param B k hb
    have hpos : 0 < S := by omega
    have hH : 0 < H := pow_pos contraction_pos _
    have hr : 2^(4000*S) ≤ R := by
      unfold R
      rw [bits_succ]
      exact Nat.pow_le_pow_right (by decide) (by unfold S;omega)
    have hw : Neighbor (2^(4000*S)) H :=
      join_horizon ih (precision_for k) (by omega) le_rfl
        (fun d hd => hD d (by omega)) hk hk'
        ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by
          change 10000 ≤ H*(S:ℝ) at hl;linarith only [hl]))
    have hR : C ≤ R := by
      exact ((show C ≤ 4000*S by omega).trans Nat.lt_two_pow_self.le).trans hr
    have hlog : 2000/H ≤ log R := by
      have hh := log_le_log (by positivity : (0:ℝ)<2^(4000*S))
        (show (2:ℝ)^(4000*S) ≤ R by exact_mod_cast hr)
      rw [log_pow] at hh
      push_cast at hh
      have hl' : 10000 ≤ H*(S:ℝ) := hl
      have ht : (S:ℝ) ≤ log R := by
        linarith only [hh,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) S),
          Nat.cast_nonneg (α:=ℝ) S]
      exact (div_le_iff₀ hH).mpr (by linarith only [hl',mul_le_mul_of_nonneg_left ht hH.le])
    rw [pow_succ']
    exact hC _ hR _ hH hlog (fun M N hm => hw M N (hr.trans hm))

private theorem threshold (B k N : ℕ) (hb : 4000000 ≤ B)
    (hn : 2^bits B (k+1) ≤ N) :
    let T : ℕ := 2^bits B k
    1 ≤ contraction^k * (T:ℝ) ∧ 2*(T:ℝ)+2 ≤ contraction^k * N := by
  let S := bits B k
  let T := 2^S
  have hs : B+12*k < S := bits_lb B k
  have ht : 1 ≤ T := one_le_pow₀ (by decide)
  have hl : 2^k ≤ T := Nat.pow_le_pow_right (by decide) (show k≤S by omega)
  have hu : (2*T+2)*2^k ≤ N := by
    rw [bits_succ] at hn
    apply le_trans (Nat.mul_le_mul_right _ (show 2*T+2 ≤ 2^2*T by omega))
    unfold T
    rw [←pow_add,←pow_add]
    exact le_trans (Nat.pow_le_pow_right (by decide) (show 2+S+k ≤ 4096*S by omega)) hn
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right (rough k) (Nat.cast_nonneg (α:=ℝ) T))
    rw [div_mul_eq_mul_div,one_mul,one_le_div (by positivity)]
    exact_mod_cast hl
  apply le_trans _ (mul_le_mul_of_nonneg_right (rough k) (Nat.cast_nonneg (α:=ℝ) N))
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  exact_mod_cast hu

theorem dyadic_rate :
    ∃ B : ℕ, ∀ k N : ℕ, 2^(2^(B+12*k)) ≤ N →
    ∀ P, Stable P →
    |mass N (fun i => P (i+1))/N - density P| ≤ 3*(1-1/2000)^k := by
  obtain ⟨B,hb,h⟩ := stable_scale
  refine ⟨B+12,?_⟩
  intro k N hn P hp
  have hn' : 2^bits B (k+1) ≤ N := by
    unfold bits
    rwa [show B+12*(k+1)=B+12+12*k by omega]
  obtain ⟨h₁,h₂⟩ := threshold B k N hb hn'
  exact (h k).accuracy hp (pow_nonneg contraction_pos.le _) h₁ h₂
    (lt_of_lt_of_le (by positivity) hn)

#print axioms dyadic_rate
end Bounds.Basin
