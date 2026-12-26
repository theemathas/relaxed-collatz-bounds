import Bounds.BasinPressureConditional

/-! An additive displacement of the terminal budget has no effect on
the upper exponential rate, uniformly over all revealed low bits.
Use a near-minimizing tilt at p itself, including the endpoint p = 0. -/
noncomputable section
namespace Bounds.BasinMean
open Density Real Filter

theorem tube_upper {p ε : ℝ} (hp : 0 ≤ p) (he : 0 < ε) (W : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ i d : ℕ, d < 2^i →
      mass (2^n) (fun x => (count i n d x:ℝ) ≤ p*n + W) ≤
        (2:ℝ)^n * exp ((n:ℝ)*(envelope p + ε)) := by
  obtain ⟨C,_,h⟩ := conditional_cdf
  letI : Nonempty (Set.Ici (0:ℝ)) := ⟨⟨0,show (0:ℝ) ≤ 0 from le_rfl⟩⟩
  obtain ⟨θ,hθ⟩ := (ciInf_lt_iff (envelope_bdd hp)).mp
    (show envelope p < envelope p + ε/2 from lt_add_of_pos_right _ (half_pos he))
  have hlim := log_error_limit (exp (C+θ.val*|W|)) 13
  filter_upwards [eventually_gt_atTop 0,hlim.eventually (gt_mem_nhds (half_pos he))] with n hn hw
  intro i d hd
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let q := p + |W|/n
  have hq : 0 ≤ q := by unfold q; positivity
  have eq : q*n = p*n + |W| := by unfold q; rw [add_mul,div_mul_cancel₀ _ hn'.ne']
  apply le_trans (b:=extensions i n d ⌊q*n⌋₊)
  · apply mass_mono le_rfl
    intro x _ hx
    rw [←count_add]
    apply Nat.add_le_add_left
    apply Nat.le_floor
    rw [eq]
    exact hx.trans (add_le_add_right (le_abs_self W) _)
  rw [←div_le_iff₀' (by positivity : 0 < (2:ℝ)^n)]
  have hz := (low_pos n ⌊q*n⌋₊).trans_le (low_extensions i n d _)
  rw [←log_le_log_iff (div_pos hz (by positivity)) (exp_pos _),log_exp]
  change (log (exp (C+θ.val*|W|))+13*log (n+1:ℝ))/n < ε/2 at hw
  rw [log_exp, div_lt_iff₀ hn'] at hw
  have ht := mul_le_mul_of_nonneg_right (envelope_le hq θ.property) hn'.le
  rw [add_mul,mul_assoc θ.val,eq] at ht
  linarith only [ht,hw,mul_le_mul_of_nonneg_right hθ.le hn'.le,
    (abs_le.mp (h i n d hd hn q hq)).2]

#print axioms tube_upper
end Bounds.BasinMean
