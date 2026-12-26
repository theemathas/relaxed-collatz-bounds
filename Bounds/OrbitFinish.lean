import Bounds.OrbitMoment
import Bounds.DensityOrdinary

/-! The least relaxed suffix under an ordinary prefix clock.
The initial operation cost, terminal cost and exception cost use the
same witness. All conditional moment results here take the odd-input
tail as a separate hypothesis. -/

noncomputable section
namespace Bounds.Resample
open Real Density Prefix
open scoped Classical

variable {C : ℝ} {x z E : ℕ}

theorem ordinary_trace (x t : ℕ) :
    ∃ a b, Trace x a b (ordinary^[t] x) 0 ∧ a+b = t := by
  induction t generalizing x with
  | zero => exact ⟨_,_,.nil _,rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨a,b,q,he⟩ := ih (ordinary x)
    by_cases hx : x%2 = 0
    · rw [show ordinary x = x/2 from if_pos hx] at q
      have h := q.down
      rw [show 2*(x/2)=x by omega] at h
      exact ⟨a,b+1,by simpa [ordinary,hx] using h,by omega⟩
    · rw [show ordinary x = 3*x+1 from if_neg hx] at q
      exact ⟨a+1,b,by simpa [ordinary,hx] using q.up,by omega⟩

def Ends (C : ℝ) (x R : ℕ) : Prop :=
  ∃ a b y i j e, Trace x a b y 0 ∧ Trace y i j 1 e ∧
    log x/20 ≤ (a:ℝ)+b ∧ (a:ℝ)+b ≤ C*log x ∧ i+j = R

def suffix (C : ℝ) (x : ℕ) :=
  if h : ∃ R, Ends C x R then Nat.find h else 0

def exceptions (x : ℕ) :=
  if hx : 0 < x then (threshold hx).choose else 0

theorem exceptions_iff (hx : 0 < x) :
    exceptions x ≤ E ↔ Trade.Feasible x 1 E := by
  rw [exceptions,dif_pos hx]
  exact ((threshold hx).choose_spec E).symm

theorem Ends.short {R : ℕ} (h : Ends C x R) : suffix C x ≤ R := by
  rw [suffix,dif_pos (show ∃ R, Ends C x R from ⟨_,h⟩)]
  exact Nat.find_min' _ h

theorem suffix_spec (hc : Density.benchmark < C) (hx : 0 < x) :
    Ends C x (suffix C x) := by
  obtain ⟨t,hl,hu,_⟩ := level_spec hc x
  obtain ⟨a,b,p,rfl⟩ := ordinary_trace x t
  obtain ⟨i,j,q,_⟩ := steps_runs (tau_attained (p.pos hx))
  obtain ⟨e,q⟩ := trace_of_runs q
  push_cast at hl hu
  have h : ∃ R, Ends C x R := ⟨_,_,_,_,_,_,_,p,q,hl,hu,rfl⟩
  rw [suffix,dif_pos h]
  exact Nat.find_spec h

theorem suffix_policy (hc : Density.benchmark < C) (hx : 0 < x) :
    TwoPart true C (suffix C x) x := by
  obtain ⟨a,b,y,i,j,e,p,q,_,hu,h⟩ := suffix_spec hc hx
  exact ⟨_,_,_,_,_,_,_,p,q,fun _ => rfl,hu,h.le⟩

theorem suffix_bounds (hc : Density.benchmark < C) (hx : 0 < x) :
    exceptions x ≤ suffix C x ∧ (tau x:ℝ) ≤ C*log x + suffix C x := by
  refine ⟨(exceptions_iff hx).mpr ?_,(suffix_policy hc hx).cost hx⟩
  obtain ⟨_,_,_,_,_,_,p,q,_,_,h⟩ := suffix_spec hc hx
  exact ⟨_,_,_,p.append q,by have := q.exceptions; omega⟩

theorem suffix_of_level {K : ℕ}
    (fin : ∀ y, 2 ≤ y → Within y 1 (K * (Nat.log 2 y)^2))
    (hx : 0 < x) (hz : Meets C z x) : suffix C x ≤ K*z^2 := by
  obtain ⟨t,hl,hu,h⟩ := hz
  obtain ⟨a,b,p,rfl⟩ := ordinary_trace x t
  obtain ⟨i,j,q,hq⟩ := quadratic_finish fin z _ (p.pos hx)
    (by have hp : 0 < 2^z := by positivity
        omega)
  obtain ⟨e,q⟩ := trace_of_runs q
  push_cast at hl hu
  exact le_trans (Ends.short ⟨_,_,_,_,_,_,p,q,hl,hu,rfl⟩) hq

theorem suffix_moments (hc : Density.benchmark < C) (h : OddTail C) :
    Moments (suffix C) := by
  obtain ⟨K,fin⟩ := quadratic_within
  have hu := (level_moments hc h).square (K:=K+1) (by omega)
  exact hu.mono (fun x hx => (suffix_of_level fin hx (level_spec hc x)).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ K)))

theorem exception_moments (hc : Density.benchmark < C) (h : OddTail C) :
    Moments exceptions :=
  (suffix_moments hc h).mono fun _ hx => (suffix_bounds hc hx).1

#print axioms suffix_spec
#print axioms suffix_bounds
#print axioms suffix_moments
#print axioms exception_moments

end Bounds.Resample
