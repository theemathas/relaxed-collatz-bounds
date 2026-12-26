import Bounds.WideCheck

/-! Absorb the square-root clock tolerance and the difference
between the ambient and individual input logarithms. -/
noncomputable section
namespace Bounds.Wide
open Real Filter Density

variable {C : ℝ} {M A d x : ℕ}

lemma paid (hc : benchmark < C) :
    ∀ᶠ M : ℕ in atTop, ∀ L l : ℝ, M*log 2 ≤ L → L ≤ l+log M →
      benchmark * L + 10^14 * √(log M * L) ≤ C*l := by
  let g := C-benchmark
  have hg : 0 < g := sub_pos.mpr hc
  have hp := log_pos (by norm_num : (1:ℝ)<2)
  have hC := benchmark_pos.trans hc
  let k := ((10:ℝ)^28+2*g*C)/(g^2*log 2)
  have hk : 0 < k := by unfold k; positivity
  have grow := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [grow.eventually (poly_exp 1 hk (by norm_num : (0:ℝ)<1)),
    eventually_ge_atTop 1] with M h hm
  change k*log M^1 ≤ exp (1*log M) at h
  rw [pow_one,one_mul,exp_log (by positivity)] at h
  have h₀ : ((10:ℝ)^28+2*g*C)*log M ≤ g^2*(M*log 2) := by
    unfold k at h
    field_simp at h
    linarith only [h]
  intro L l hL hl
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left hL (sq_nonneg g))
  have h₂ : 0 ≤ log M := log_nonneg (by exact_mod_cast hm)
  have h₃ : 0 < L := lt_of_lt_of_le (by positivity) hL
  have h₄ : 2*g*10^14*√(log M*L) ≤ g^2*L + 10^28*log M := by
    apply le_of_mul_le_mul_right _ h₃
    linarith only [sq_nonneg (g*L-10^14*√(log M*L)),
      sq_sqrt (show 0 ≤ log M*L by positivity)]
  apply le_of_mul_le_mul_left _ (show 0<2*g by positivity)
  have h₅ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*g*C by positivity)
  dsimp [g] at *
  linarith only [h₁,h₄,h₅]

lemma ambient (hm : 0 < M) (hx : 2^M ≤ M*x) (A d : ℕ) :
    M*log 2 ≤ log (3^A*2^M : ℕ) ∧
    log (3^A*2^M : ℕ) ≤ log (3^A*x+d : ℕ)+log M := by
  have h₀ : 0 < x := by
    by_contra! hn
    simp [show x=0 by omega] at hx
  constructor
  · have h : 2^M ≤ 3^A*2^M := Nat.le_mul_of_pos_left _ (by positivity)
    have h₁ := log_le_log (by positivity : 0 < ((2^M : ℕ):ℝ)) (Nat.cast_le.mpr h)
    rwa [Nat.cast_pow,Nat.cast_ofNat,log_pow] at h₁
  rw [←log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  exact_mod_cast (show 3^A*2^M ≤ (3^A*x+d)*M from (Nat.mul_le_mul_left _ hx).trans
    (by rw [add_mul]; exact (le_of_eq (by ring)).trans (Nat.le_add_right _ _)))

lemma small_mass (hm : 0<M) :
    mass (2^M) (fun x => M*x < 2^M) ≤ (2:ℝ)^M * (2/M) := by
  have hp : 0 < (M:ℝ) := by positivity
  have h₁ : (1:ℝ) ≤ 2^M/M := by
    rw [le_div_iff₀ hp,one_mul]
    exact_mod_cast (Nat.lt_two_pow_self.le : M ≤ 2^M)
  apply le_trans (mass_width (d:=(2:ℝ)^M/M) (by positivity) ?_) (by
    rw [mul_div_assoc',mul_comm _ (2:ℝ),mul_div_assoc];linarith only [h₁])
  intro i j _ hj
  apply le_trans _ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  rw [le_div_iff₀ hp,mul_comm]
  exact_mod_cast hj.le

end Bounds.Wide
