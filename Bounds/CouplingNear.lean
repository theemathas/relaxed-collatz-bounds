import Bounds.CouplingReserve
import Bounds.CouplingMerge
import Bounds.CouplingPrefix

/-! At tied counts, use the short shrinking prefix to pay for
the loss of one low bit of randomness when the parities differ. -/
noncomputable section
namespace Bounds.Coupling
open Real Finset Density

variable {q : ℝ} {x y s D b j : ℕ}

theorem child_bound (hq : 0 ≤ q) (hu : q ≤ 1) (hs : s%2 ≠ 0)
    (ih : Bound q (bank D) b) (hj : j ≤ 3)
    (h : |(x:ℝ)-y| ≤ D) :
    child q b j 0 x y s ≤ half q^b * reward q (bank D) (cap D) := by
  rw [child,zero_add]
  rcases le_total (ups j y) (ups j x) with he|he
  · apply joint_bound hq hu hs ih he
    have h₁ : ((ups j x-ups j y:ℕ):ℝ) ≤ 3 := by
      exact_mod_cast (Nat.sub_le ..).trans ((ups_le j x).trans hj)
    unfold cap
    linarith only [small_gap hj h he,h₁]
  rw [joint_symm]
  apply joint_bound hq hu hs ih he
  have h₁ : ((ups j y-ups j x:ℕ):ℝ) ≤ 3 := by
    exact_mod_cast (Nat.sub_le ..).trans ((ups_le j y).trans hj)
  unfold cap
  rw [abs_sub_comm] at h
  linarith only [small_gap hj h he,h₁]

theorem pair_le_one (hq : 0 ≤ q) (hu : q ≤ 1) (b x y s : ℕ) :
    pair q b 0 x y s ≤ 1 := by
  rw [← avg_const b 1]
  exact avg_mono _ fun _ =>
    max_le (pow_le_one₀ hq hu) (pow_le_one₀ hq hu)

theorem near (hq : 0 ≤ q) (hu : q ≤ 1) (hl : (1-q)*bank D ≤ 1)
    (ih : ∀ n < b, Bound q (bank D) n ∧ Near q D n) : Near q D b := by
  intro x y s h hD hs
  rcases h.eq_or_lt with rfl|hh
  · rw [same hq _ _ hs]
    exact le_mul_of_one_le_right (pow_nonneg (half_pos hq).le _) (reward_reserve hu hl _).1
  obtain ⟨j,i,hj,hj',hi,h₁,h₂,h₃⟩ := shrink hh hs
  by_cases hb : j ≤ b
  swap
  · exact (pair_le_one hq hu _ _ _ _).trans (too_short hq hu hl (by omega) (by omega) hD)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨ih₁,ih₂⟩ := ih n (by omega)
  rw [pair_split,pow_zero,one_mul]
  apply absorb_avg hq hu hl hj' hi h₃ hD
  · intro z
    apply child_bound hq hu hs ih₁ hj'
    push_cast
    rw [abs_le]
    have h₄ : (x:ℝ) ≤ y := by exact_mod_cast hh.le
    have h₅ : (y:ℝ) ≤ x+D := by exact_mod_cast show y ≤ x+D by omega
    constructor <;> linarith
  rw [child,zero_add,h₁]
  apply le_trans (joint_le hq hu le_rfl)
  rw [Nat.sub_self]
  exact ih₂ _ _ _ h₂ (by omega) (odd hs _)

end Bounds.Coupling
