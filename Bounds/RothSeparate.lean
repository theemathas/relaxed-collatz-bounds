import Bounds.RothGap
import Bounds.ProgressionBasic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A two-base gap implies a bound on rational approximation with
a free numerator and denominator. Transfer all sufficiently large
gap scales to all sufficiently large progression scales. -/

namespace Bounds.Roth
open Real Filter Ridout

variable {r s C m a b p q D : ℕ}

private lemma absolute_distance (x y : ℕ) :
    |(x:ℝ)-y| = (Nat.dist x y:ℝ) := by
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)),← Nat.cast_sub h]
    simp [Nat.dist,Nat.sub_eq_zero_of_le h]
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)),← Nat.cast_sub h]
  simp [Nat.dist,Nat.sub_eq_zero_of_le h]

private lemma binary_log {x : ℕ} (hx : 0 < x) (hu : x ≤ 2^(C*m)) :
    log x ≤ C * (m:ℝ) := by
  have h := log_le_log (by exact_mod_cast hx : (0:ℝ) < x)
    (by exact_mod_cast hu : (x:ℝ) ≤ 2^(C*m))
  rw [Real.log_pow,Nat.cast_mul] at h
  exact h.trans (mul_le_of_le_one_right (by positivity)
    (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))

/-- Approximation by p/q when one gap scale is available. Only
q·r^a and s^b have prescribed upper bounds. -/
theorem gap_distance (h : Gap r s C m) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hq : 0 < q) (hn : q*r^a ≠ p*s^b)
    (hx : q*r^a ≤ 2^D) (hy : s^b ≤ 2^D) (hD : D+1 ≤ C*m) :
    s^b < Nat.dist (q*r^a) (p*s^b) * (q*2^(2*m)) := by
  by_contra! he
  let X := q*r^a
  let Y := p*s^b
  have hX : 0 < X := by unfold X; positivity
  have hY : 0 < Y := by unfold Y; positivity
  have hd : Nat.dist X Y ≤ 2^D :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans (he.trans hy)
  have hu : X ≤ 2^(C*m) := hx.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hv : Y ≤ 2^(C*m) := calc
    _ ≤ X + Nat.dist X Y := by unfold Nat.dist; omega
    _ ≤ 2^D + 2^D := Nat.add_le_add hx hd
    _ ≤ _ := by rw [← mul_two,← pow_succ]; exact Nat.pow_le_pow_right (by decide) hD
  have hl := h X Y a b hX hY hn (dvd_mul_left _ _) (dvd_mul_left _ _)
    (binary_log hX hu) (binary_log hY hv)
  rw [absolute_distance] at hl
  have he' : exp (m:ℝ) ≤ 2^(2*m) := by
    rw [pow_mul,← show exp 1 ^ m = exp (m:ℝ) by rw [← exp_nat_mul,mul_one]]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [Real.exp_one_lt_three]) _
  apply hl.not_ge
  calc
    _ ≤ (2:ℝ)^(2*m)*X*Nat.dist X Y := by gcongr
    _ = (r:ℝ)^a*(Nat.dist X Y*(q*(2:ℝ)^(2*m))) := by
      unfold X
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast he) (by positivity)

/-- All sufficiently large progression scales, including those
between successive multiples of 40. -/
theorem eventual_separate (hi : IndexTheorem) (h : Auxiliary) (C : ℕ) :
    ∀ᶠ M : ℕ in atTop, Progression.Separate M (C*M) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (eventual_gap hi h (show 0<3 by decide) (show 0<2 by decide) (160*C+9))
  filter_upwards [eventually_ge_atTop (40*(T+1))] with M hM
  let m := M/40
  have hm : T ≤ m := by unfold m; omega
  have hhi : M ≤ 80*m := by unfold m; omega
  intro a b p q ha hb hlo hp hq hq'
  have hn : q*3^a ≠ p*2^b := by
    intro he
    have hd : 2^b ∣ q*3^a := by rw [he]; exact dvd_mul_left _ _
    have hcop : Nat.Coprime (2^b) (3^a) := (by decide : Nat.Coprime 2 3).pow _ _
    have hh := (Nat.le_of_dvd hq (hcop.dvd_of_dvd_mul_right hd)).trans hq'
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (show M/10 < b by omega)).not_ge hh
  let D := M/10 + 2*(C*M)
  have hx : q*3^a ≤ 2^D := by
    unfold D
    rw [pow_add]
    exact Nat.mul_le_mul hq' ((Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) a).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)))
  have hy : 2^b ≤ 2^D := Nat.pow_le_pow_right (by decide) (by unfold D; omega)
  have hD : D+1 ≤ (160*C+9)*m := by
    have h₀ : M/10+1 ≤ 9*m := by unfold m; omega
    unfold D
    nlinarith only [Nat.mul_le_mul_left C hhi,h₀]
  refine (gap_distance (hT m hm) (by decide) (by decide) hp hq hn hx hy hD).trans_le ?_
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul_right _ hq').trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold m; omega)

end Bounds.Roth
