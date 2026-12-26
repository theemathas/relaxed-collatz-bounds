import Bounds.Budget
import Bounds.DensityStage

/-! Transfer successful dyadic blocks to natural numbers while
maintaining both budgets at every successful boundary. -/

noncomputable section
namespace Bounds.Budget
open Density RelaxedCollatz Real Finset
open scoped Classical

/-- Reserve S steps of slack for the final stage. -/
def Planned (C ρ : ℝ) (S x : ℕ) : Prop :=
  ∃ a b y e i j f, Trace x a b y e ∧ Trace y i j 1 f ∧
    (e:ℝ) ≤ ρ*log x ∧ (a:ℝ)+b ≤ C*log x ∧ i+j ≤ S

theorem Planned.fit {C ρ U V : ℝ} {S x : ℕ} (p : Planned C ρ S x)
    (hU : (S:ℝ) ≤ (U-C)*log x) (hV : (S:ℝ) ≤ (V-ρ)*log x) : Fits U V x := by
  obtain ⟨a,b,y,e,i,j,f,q,r,he,hl,hs⟩ := p
  have h₁ : (i:ℝ)+j ≤ S := by exact_mod_cast hs
  have h₂ : (f:ℝ) ≤ i := by exact_mod_cast r.exceptions
  refine ⟨_,_,_,q.append r,?_,?_⟩ <;> push_cast <;>
    linarith only [h₁,h₂,he,hl,hU,hV,Nat.cast_nonneg (α:=ℝ) j]

/-- One successful block. The buffer D absorbs its offset and bounds
the reciprocal of its slope. -/
def JointBlock (C ρ : ℝ) (D x : ℕ) : Prop :=
  ∃ a b y e, Mark x a b y e ∧ ((e:ℝ) ≤ ρ*(-log (slope a b))) ∧
    slope a b ≤ 1/2 ∧ 1 ≤ slope a b*D ∧ a < D ∧
    (a:ℝ)+b ≤ C*(-log (slope a b))

/-- A sequence of successful blocks with ideal endpoint at least one. -/
def JourneyPair (C ρ : ℝ) (x y : ℕ) : Prop :=
  ∃ a b e, Mark x a b y e ∧ ((e:ℝ) ≤ ρ*(-log (slope a b))) ∧
    1 ≤ slope a b*x ∧ (a:ℝ)+b ≤ C*(-log (slope a b))

theorem JourneyPair.nil {C ρ : ℝ} {x : ℕ} (hx : 0 < x) :
    JourneyPair C ρ x x := by
  refine ⟨0,0,0,.nil _,by simp,?_,?_⟩
  · simpa using (by exact_mod_cast hx : (1:ℝ) ≤ x)
  simp

theorem final_charge {x a b : ℕ} {e C : ℝ} (hc : 0 ≤ C)
    (h : 1 ≤ slope a b*x) (ht : e ≤ C*(-log (slope a b))) :
    e ≤ C*log x := by
  have hx : 0 < (x:ℝ) := by
    by_contra! hn
    linarith only [h,mul_nonpos_of_nonneg_of_nonpos (slope_pos a b).le hn]
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ hc
  have h' := log_nonneg h
  rw [log_mul (slope_pos a b).ne' hx.ne'] at h'
  linarith

theorem journey_extend {x a b y e D : ℕ} {C ρ : ℝ}
    (p : Mark x a b y e) (hp : (e:ℝ) ≤ ρ*(-log (slope a b)))
    (ht : (a:ℝ)+b ≤ C*(-log (slope a b))) (ha : a ≤ D) (hy : 2*D ≤ y)
    (s : JointBlock C ρ D y) :
    ∃ z < y, JourneyPair C ρ x z := by
  obtain ⟨i,j,z,f,q,hq,hs,hf,hi,hc⟩ := s
  have hi' : (i:ℝ) < D := Nat.cast_lt.mpr hi
  have hy' : 2*(D:ℝ) ≤ y := by exact_mod_cast hy
  have ha' : (a:ℝ) ≤ D := Nat.cast_le.mpr ha
  refine ⟨z,?_,a+i,b+j,e+f,p.append q,?_,?_,?_⟩
  · apply Nat.cast_lt (α := ℝ) |>.mp
    linarith only [q.upper,hi',hy',mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) y)]
  · rw [slope_add,log_mul (slope_pos a b).ne' (slope_pos i j).ne',Nat.cast_add]
    linarith only [hp,hq]
  · have hh : (D:ℝ) ≤ slope a b*x := by linarith only [p.upper,ha',hy']
    rw [slope_add]
    linarith only [hf,mul_le_mul_of_nonneg_left hh (slope_pos i j).le]
  · rw [slope_add,log_mul (slope_pos a b).ne' (slope_pos i j).ne']
    push_cast
    linarith only [ht,hc]

/-- The first failure of the block strategy must occur at a mark.
The use of the least attainable y avoids choosing a particular policy. -/
theorem planned_of_not_hit {x T D S : ℕ} {C ρ : ℝ}
    {B : ℕ → Prop} (hc : 0 ≤ C) (he : 0 ≤ ρ)
    (step : ∀ y, ¬ B y → JointBlock C ρ D y)
    (finish : ∀ y, 0 < y → y < 2*D → Within y 1 S)
    (hx : 0 < x) (ht : ⌊C*log x⌋₊ ≤ T) (hd : T ≤ D)
    (good : ¬ Hit B T D x) : Planned C ρ S x := by
  have hex : ∃ y, JourneyPair C ρ x y := ⟨x,.nil hx⟩
  set y := Nat.find hex
  obtain ⟨a,b,e,p,hp,h1,h2⟩ := Nat.find_spec hex
  have cost := journey_cost hc h1 h2
  have hab : a+b ≤ T := by
    apply le_trans _ ht
    apply Nat.le_floor
    simpa using cost
  have hsmall : y < 2*D := by
    by_contra! hy
    have hn : ¬ B y := fun hb => good ⟨a,b,y,e,p,hab,hy,hb⟩
    obtain ⟨z,hz,q⟩ := journey_extend p hp h2 (by omega) hy (step y hn)
    exact hz.not_ge (Nat.find_min' hex q)
  obtain ⟨i,j,q,hq⟩ := finish y (p.path.pos hx) hsmall
  obtain ⟨f,pf⟩ := trace_of_runs q
  exact ⟨a,b,y,e,i,j,f,p.path,pf,final_charge he h1 hp,cost,hq⟩

theorem mass_planned {N D S : ℕ} {C ρ r : ℝ}
    {B : ℕ → Prop} (hc : 0 ≤ C) (he : 0 ≤ ρ)
    (step : ∀ y, ¬ B y → JointBlock C ρ D y)
    (finish : ∀ y, 0 < y → y < 2*D → Within y 1 S)
    (hD : 0 < D) (ht : ⌊C*log N⌋₊ ≤ D) (hr : 0 ≤ r)
    (hB : ∀ M : ℕ, mass M B ≤ ((M:ℝ)+D)*r) :
    mass N (fun x => 0 < x ∧ ¬ Planned C ρ S x) ≤
      4*N*(C*log N+1)^3*r := by
  let T := ⌊C*log N⌋₊
  apply (mass_mono (Q := Hit B T D) le_rfl ?_).trans
  · apply (mass_hit hD ht hr hB).trans
    have hn : 0 ≤ log (N:ℝ) := by
      by_cases h : N = 0
      · simp [h]
      exact log_nonneg (by exact_mod_cast show 1 ≤ N by omega)
    have ht' := Nat.floor_le (mul_nonneg hc hn)
    gcongr
  intro x hx h
  by_contra hg
  have hm : log (x:ℝ) ≤ log (N:ℝ) :=
    log_le_log (by exact_mod_cast h.1) (Nat.cast_le.mpr hx.le)
  exact h.2 (planned_of_not_hit hc he step finish h.1
    (Nat.floor_mono (mul_le_mul_of_nonneg_left hm hc)) ht hg)

end Bounds.Budget
