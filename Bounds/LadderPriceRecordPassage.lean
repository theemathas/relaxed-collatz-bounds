import Bounds.PriceTicks
import Bounds.SpeedRecordTight

/-!
# Weighted first passages

Split a trace when the halving count first reaches the requested
level plus the rounded price. Record both halves with their exact
exception counts, and retain the suffix after a possible initial up.
-/

noncomputable section
namespace Bounds.Price
open Density

variable {t c : ℝ} {x y a b e i u v r : ℕ}

theorem passage (ht : 0 ≤ t) (hc : 2 ≤ c) (p : Trace x a b y e)
    (h₀ : v < i + ticks t c u r)
    (h₁ : i + ticks t c (u+a) (r+e) ≤ v+b) :
    ∃ A B E z, A ≤ a ∧ B ≤ b ∧ E ≤ e ∧
      i + ticks t c (u+A) (r+E) = v+B ∧ Speed.Tight x A B z ∧
      Trace x A B z E ∧ Trace z (a-A) (b-B) y (e-E) ∧
      (v+1 = i + ticks t c u r → 0 < A →
        ∃ F ≤ E, Trace (3*x+1) (A-1) B z F) := by
  induction p generalizing u v r with
  | nil => simp only [Nat.add_zero] at h₁; omega
  | @up x a b y e p ih =>
    let d := if x%2 = 0 then 1 else 0
    change i + ticks t c (u+(a+1)) (r+(e+d)) ≤ v+b at h₁
    rw [show u+(a+1)=u+1+a by omega, show r+(e+d)=r+d+e by omega] at h₁
    have hu := ticks_mono ht hc (Nat.le_add_right u 1) (Nat.le_add_right r d)
    obtain ⟨A,B,E,z,hA,hB,hE,hz,htight,hpre,hpost,-⟩ :=
      ih (v:=v) (u:=u+1) (r:=r+d) (by omega) h₁
    have hh := ticks_rise ht hc (Nat.le_add_right u (A+1)) (Nat.le_add_right r (E+d))
    rw [show u+1+A = u+(A+1) by omega,show r+d+E=r+(E+d) by omega] at hz
    refine ⟨A+1,B,E+d,z,by omega,hB,by omega,hz,.up htight (by omega),
      .up hpre,?_,fun _ _ => ⟨E,Nat.le_add_right ..,by simpa using hpre⟩⟩
    change Trace z (a+1-(A+1)) (b-B) y (e+d-(E+d))
    simpa only [Nat.add_sub_add_right] using hpost
  | @down x a b y e p ih =>
    by_cases he : v+1 = i+ticks t c u r
    · refine ⟨0,1,0,x,by omega,by omega,by omega,by simpa using he.symm,
        .down (.nil x),.down (.nil x),by simpa using p,by omega⟩
    obtain ⟨A,B,E,z,hA,hB,hE,hz,htight,hpre,hpost,-⟩ :=
      ih (v:=v+1) (u:=u) (r:=r) (by omega) (by omega)
    refine ⟨A,B+1,E,z,hA,by omega,hE,by omega,.down htight,.down hpre,
      ?_,fun h => (he h).elim⟩
    rwa [Nat.succ_sub_succ_eq_sub]

end Bounds.Price
