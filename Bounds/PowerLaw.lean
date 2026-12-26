import Bounds.PowerTerminal
import Bounds.LadderTaoJoint
import Bounds.OrbitLevel

/-! Power tail for visits to a small integer under an ordinary
physical clock. The cutoff is exponential in the desired bit length. -/
noncomputable section
namespace Bounds.Resample
open Real Filter Density

variable {C : ℝ}

theorem uniform_power (hc : benchmark < C) (hs : StepLaw C) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ h : ℕ in atTop,
      ∀ z N : ℕ, 10000*h ≤ z → fail C z N ≤ K*exp (-c*h) := by
  obtain ⟨ε,hε,hm⟩ := eventual_move hc
  obtain ⟨K,hK,he⟩ := hs 2 ε hε
  obtain ⟨U,hU⟩ := eventually_atTop.1 (hm.and he)
  obtain ⟨c,hc',ht⟩ := terminal_power hc
  refine ⟨c,10+2*K,hc',by positivity,?_⟩
  filter_upwards [ht,eventually_ge_atTop U] with h ht hh z N hz
  let E := exp (c*h)
  have hE : 0 < E := exp_pos _
  suffices H : ∀ M : ℕ, fail C z M + 2*K/max E (scale M+1:ℝ) ≤ (10+2*K)/E by
    rw [neg_mul,exp_neg,←div_eq_mul_inv]
    exact le_trans (le_add_of_nonneg_right (by positivity)) (H N)
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
  have hh' : 2*K/max E (scale M+1:ℝ) ≤ 2*K/E :=
    div_le_div_of_nonneg_left (by positivity) hE (le_max_left ..)
  rcases le_or_gt (scale M:ℝ) E with hl|hl
  · rw [add_div]
    apply add_le_add _ hh'
    simpa only [E,neg_mul,exp_neg,div_eq_mul_inv] using ht z M hz hl
  rcases le_or_gt (fail C z M) 0 with hf|hf
  · rw [add_div]; exact add_le_add (hf.trans (by positivity)) hh'
  have hM : U ≤ M := le_trans (by
      have := Nat.lt_two_pow_self (n:=1000*h)
      omega : U ≤ 2^(1000*h)) (low_size hc hz hf)
  obtain ⟨⟨hd,h₁⟩,h₂⟩ := hU M hM
  obtain ⟨s,h₃,h₄⟩ := h₂ z (fun s hs => (h₁ s hs).1)
  have hh₁ := (h₁ s h₃).2
  let Y := nextN M (scale M) s
  have hy : Y < M := by
    by_contra! h
    have : scale M ≤ scale Y := Nat.div_le_div_right (Nat.log_mono_right h)
    exact hh₁.not_ge this
  have ht' := charge (x:=scale M) (y:=scale Y) (by exact_mod_cast hd)
    (by exact_mod_cast (show scale Y + 1 ≤ scale M from hh₁)) hE hl.le hK
  linarith only [ih Y hy,h₄,ht']

theorem power (hc : benchmark < C) : OddPower C := by
  obtain ⟨c,K,hc',hK,h⟩ := uniform_power hc (law Tao.joint C)
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  let U := max K 1
  have hu : 1 ≤ U := le_max_right ..
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one hu
  refine ⟨c/10000,U*exp (c*(T+1:ℝ)),by positivity,by positivity,fun z N => ?_⟩
  rw [mul_assoc,←exp_add]
  let a := z/10000
  have ha : (z:ℝ) ≤ 10000*(a+1:ℝ) := by
    exact_mod_cast (show z ≤ 10000*(a+1) by unfold a; omega)
  rcases le_or_gt T a with ht|ht
  · apply le_trans (hT a ht z N (by unfold a; omega))
    refine mul_le_mul (le_max_left ..) (exp_le_exp.mpr ?_) (by positivity) hU.le
    linarith only [mul_le_mul_of_nonneg_left ha hc'.le,mul_nonneg hc'.le (Nat.cast_nonneg (α:=ℝ) T)]
  apply le_trans (fail_le ..)
  refine one_le_mul_of_one_le_of_one_le hu (one_le_exp ?_)
  have hl : (a:ℝ) ≤ T := by exact_mod_cast ht.le
  linarith only [mul_le_mul_of_nonneg_left ha hc'.le,mul_le_mul_of_nonneg_left hl hc'.le]

#print axioms power
end Bounds.Resample
