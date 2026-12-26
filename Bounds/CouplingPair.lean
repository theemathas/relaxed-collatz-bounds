import Bounds.CouplingNear

/-! Uniform bounded variation of tilted ordinary moments, for pairs
of nearby affine inputs, at all finite binary precisions. -/
noncomputable section
namespace Bounds.Coupling
open Density Real

variable {x y s b D d : ℕ} {q : ℝ}

theorem at_tie (hq : 0.999 ≤ q) (hu : q ≤ 1) (hs : s%2 ≠ 0)
    (hD : 100000000000^2 ≤ D) (hl : (1-q)*bank D ≤ 1)
    (ih : Bound q (bank D) b) (hn : Near q D (b+1)) (h : x ≤ y) :
    pair q (b+1) 0 x y s ≤ half q^(b+1) * reward q (bank D) (pot 0 x y) := by
  by_cases he : y-x ≤ D
  · apply (hn x y s h he hs).trans
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (half_pos (by linarith : 0 ≤ q)).le _)
    apply reward_le hu
    linarith [pot_nonneg 0 x y,reserve_big D (y-x),cap_big D]
  apply far hq hu hs ih hl
  unfold amp gap
  rw [pow_zero,div_one,abs_sub_comm,abs_of_nonneg
    (sub_nonneg.mpr (by exact_mod_cast h : (x:ℝ) ≤ y)),Real.le_sqrt (by norm_num)
      (sub_nonneg.mpr (by exact_mod_cast h : (x:ℝ) ≤ y))]
  rw [← Nat.cast_sub h]
  exact_mod_cast hD.trans (le_of_not_ge he)

theorem uniform (hq : 0.999 ≤ q) (hu : q ≤ 1)
    (hD : 100000000000^2 ≤ D) (hl : (1-q)*bank D ≤ 1) (b : ℕ) :
    Bound q (bank D) b ∧ Near q D b := by
  have hq₀ : 0 ≤ q := by linarith
  induction b using Nat.strong_induction_on with
  | h b ih =>
    have hn := near hq₀ hu hl ih
    refine ⟨?_,hn⟩
    intro d x y s hs
    cases b with
    | zero =>
      rw [pair_zero hq₀ hu,pow_zero,one_mul,reward]
      have h : 0 ≤ bank D := by unfold bank reserve cap; positivity
      have := pot_nonneg d x y
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu) (by positivity))
    | succ b =>
      have hi := (ih b (by omega)).1
      cases d with
      | succ d => exact one_step_pos (by omega) hq hu hs hi
      | zero =>
        rcases le_total x y with h|h
        · exact at_tie hq hu hs hD hl hi hn h
        rw [pair_symm,pot_zero,amp_symm,← pot_zero]
        exact at_tie hq hu hs hD hl hi hn h

/-- At slope gaps 0 or 1 and bounded relative displacement, the
normalized moment of the better continuation is at most 1+O(1-q). -/
theorem variation :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℝ, 0.999 ≤ q → q ≤ 1 → (1-q)*K ≤ 1 →
      ∀ b d x y s : ℕ, d ≤ 1 → s%2 ≠ 0 → |gap d x y| ≤ 201 →
        pair q b d x y s ≤ half q^b*(1+(1-q)*K) := by
  let D := 100000000000^2
  have h : 0 ≤ bank D := by unfold bank reserve cap; positivity
  refine ⟨bank D+2000000000, by linarith, ?_⟩
  intro q hq hu hl b d x y s hd hs hg
  have hl' : (1-q)*bank D ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hu)) hl
  apply ((uniform hq hu (le_refl D) hl' b).1 d x y s hs).trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (half_pos (by linarith : 0 ≤ q)).le _)
  apply reward_le hu
  have h₁ : amp d x y ≤ 15 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
  have h₂ : (d:ℝ) ≤ 1 := by exact_mod_cast hd
  linarith only [h₁,h₂,pot_upper d x y]

end Bounds.Coupling
