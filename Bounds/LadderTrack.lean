import Bounds.LadderGate
import Bounds.LadderPolicyAll
import Bounds.EntropyPassage

/-!
# Tracking the terminal part of an ordinary trajectory

The time of first passage to each real threshold is compared with a
single random centering, the score with penalty one. Thresholds may vary
over the whole interval from 2^u to 2^z.
-/

noncomputable section
namespace Bounds.Track
open Real Density Finset Variable Resample Plan Filter
open scoped Classical

variable {x z d t k u : ℕ} {y A : ℝ}

def Cross (y : ℝ) (x t : ℕ) : Prop :=
  (Prefix.ordinary^[t] x : ℝ) ≤ y ∧ ∀ j<t, y<(Prefix.ordinary^[j] x : ℝ)

theorem Cross.forward (h : Cross y x t) (hk : k≤t) :
    Cross y (Prefix.ordinary^[k] x) (t-k) := by
  refine ⟨?_,fun j hj => ?_⟩
  · rw [←Function.iterate_add_apply,Nat.sub_add_cancel hk]
    exact h.1
  rw [←Function.iterate_add_apply]
  exact h.2 _ (by omega)

theorem Cross.back (h : Cross y (Prefix.ordinary^[k] x) t)
    (hk : ∀ j<k, y < (Prefix.ordinary^[j] x:ℝ)) : Cross y x (t+k) := by
  refine ⟨?_,fun j hj => ?_⟩
  · rw [Function.iterate_add_apply]
    exact h.1
  rcases lt_or_ge j k with he|he
  · exact hk j he
  have hh := h.2 (j-k) (by omega)
  rw [←Function.iterate_add_apply,Nat.sub_add_cancel he] at hh
  exact hh

theorem Cross.unique {t' : ℕ} (h : Cross y x t) (h' : Cross y x t') : t=t' := by
  rcases lt_trichotomy t t' with ht|ht|ht
  · exact (h.1.not_gt (h'.2 _ ht)).elim
  · exact ht
  exact (h'.1.not_gt (h.2 _ ht)).elim

def Near (u z : ℕ) (A : ℝ) (x : ℕ) : Prop :=
  ∀ y : ℝ, (2:ℝ)^u ≤ y → y ≤ (2:ℝ)^z →
    ∃ t : ℕ, Cross y x t ∧ |(score 1 x:ℝ)-t-rate*log y| ≤ A*√z

theorem shift (he : score 1 x = k+score 1 (Prefix.ordinary^[k] x))
    (hk : ∀ j<k, (2:ℝ)^z < (Prefix.ordinary^[j] x:ℝ)) :
    Near u z A (Prefix.ordinary^[k] x) ↔ Near u z A x := by
  constructor
  · intro h y hy h'
    obtain ⟨t,ht,ha⟩ := h y hy h'
    refine ⟨_,ht.back (fun j hj => h'.trans_lt (hk _ hj)),?_⟩
    rw [he,Nat.cast_add,Nat.cast_add,add_comm (k:ℝ),add_sub_add_right_eq_sub]
    exact ha
  intro h y hy h'
  obtain ⟨t,ht,ha⟩ := h y hy h'
  have hh : k≤t := le_of_not_gt fun h => ht.1.not_gt (h'.trans_lt (hk _ h))
  refine ⟨_,ht.forward hh,?_⟩
  rw [he,Nat.cast_add,add_comm (k:ℝ),add_sub_assoc,←neg_sub (t:ℝ),←Nat.cast_sub hh,
    ←sub_eq_add_neg] at ha
  exact ha

theorem stable (hz : z≤d) (u : ℕ) (A : ℝ) : Gate.Stable d (Near u z A) := by
  intro x hx k hk
  have h₁ : 2^(150*d) ≤ x := le_of_not_gt fun h => hx (.inl h)
  have h₂ : 40*d ≤ clock 1 (2*x+1) := le_of_not_gt fun h => hx (.inr h)
  apply shift (optimal (hk.trans h₂))
  intro j hj
  obtain ⟨a,b,p,he⟩ := Resample.ordinary_trace (2*x+1) j
  apply lt_of_lt_of_le _ p.lower
  unfold Density.slope
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity),←pow_add]
  have hh : (2:ℝ)^(z+b)<((2*x+1:ℕ):ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2)
      (show z+b≤150*d by omega)).trans_lt (by omega)
  exact hh.trans_le (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (one_le_pow₀ (by norm_num)))

theorem even (hx : 0<x) : score 1 (2*x) = 1+score 1 x := by
  have he : Prefix.ordinary^[1] (2*x) = x := by simp [Prefix.ordinary]
  rcases Nat.eq_zero_or_pos (clock 1 (2*x)) with ht|ht
  · apply le_antisymm (Plan.even x 1).2
    rw [←at_clock 1 (2*x),ht,fee,Function.iterate_zero_apply,
      Nat.mul_comm 2, Nat.log_mul_base (by decide) hx.ne']
    linarith only [now 1 x,Nat.zero_le (Nat.log 2 x)]
  rw [optimal (show 1 ≤ clock 1 (2*x) from ht),he]

theorem even_shift (hx : 2^z < 2*x) : Near u z A x ↔ Near u z A (2*x) := by
  have he : Prefix.ordinary^[1] (2*x) = x := by simp [Prefix.ordinary]
  have h : score 1 (2*x) = 1+score 1 (Prefix.ordinary^[1] (2*x)) := by
    have h₀ := Nat.zero_le (2^z)
    rw [he,even (by omega : 0<x)]
  have hh : ∀ j<1, (2:ℝ)^z < (Prefix.ordinary^[j] (2*x):ℝ) := by
    intro j hj
    rw [show j=0 by omega, Function.iterate_zero_apply]
    exact_mod_cast hx
  simpa only [he] using (shift (u:=u) (A:=A) h hh)

end Bounds.Track
