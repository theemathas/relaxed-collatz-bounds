import Bounds.ProgressGap
import Bounds.ProgressScale
import Bounds.PowerLaw
import Bounds.EntropyProgressLaw
import Bounds.LadderClockOdd

/-! Ordinary Collatz with a square-root clock tolerance, uniformly
in a positive power range of ternary progressions. -/
noncomputable section
namespace Bounds.Progress
open Real Filter Resample Density Prefix

theorem odd_strong : OddStrong := by
  obtain ⟨B,_,K,hK,h⟩ := uniform 1
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  obtain ⟨L,hL,h₁⟩ := floor_budget M B
  obtain ⟨U,a,A,hU,ha,hA,h₂⟩ := Clock.odd_log (Resample.power (by linarith))
  refine ⟨L,U,a,A+4+2004*K,hL,hU,ha,by positivity,?_⟩
  intro N e j z u hu hh hj
  obtain ⟨hn,hb,hp,hs,he⟩ := h₁ N e hh
  let Y := 3^e*N
  have hN : 0<N := by by_contra! hx; simp [Nat.eq_zero_of_le_zero hx] at hp
  have hy : log N ≤ log Y := log_le_log (by positivity)
    (by exact_mod_cast (show N ≤ Y from Nat.le_mul_of_pos_left _ (by positivity)))
  let C := Clock.price Y u
  have hg := hM N hn e j hb hj C z
  have hi := h₂ Y z u hu
  have ho : 0 < (scale N:ℝ) := by exact_mod_cast hs
  rw [pow_one] at hg
  have hk := (hg.trans (add_le_add_left hi _)).trans
    (merge_loss hA hK (by positivity) (by positivity) hp hy ho he)
  let P := fun x : ℕ => ¬ hit C Y z (3^e*x+j)
  change mass N P / N ≤ _ at hk
  rw [div_le_iff₀ (by positivity)] at hk
  refine le_trans (mass_mono (Q:=P) le_rfl ?_) (hk.trans_eq (by ring))
  intro x _ hbad hhit
  obtain ⟨t,_,ht,hv⟩ := hhit
  have hv' : C*log Y = Density.benchmark * log Y + 10^12 * √(u * log Y) :=
    Clock.paid (hp.trans_le hy) u
  exact hbad ⟨t,ht.trans_eq hv',hv⟩

theorem strong : StrongLaw := of_strong odd_strong

#print axioms odd_strong
#print axioms strong

end Bounds.Progress
