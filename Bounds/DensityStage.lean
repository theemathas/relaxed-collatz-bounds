import Bounds.DensityTransfer

/-! Iterating successful blocks. We only require a contracting prefix
with a cost bound in terms of its multiplicative gain. This permits both
ordinary and relaxed policies. -/

noncomputable section
namespace Bounds.Density
open RelaxedCollatz Real Finset
open scoped Classical

/-- A prefix costing at most C log x followed by a suffix of at most S
operations. Set ordinary to true to rule out every exceptional up in the
prefix. -/
def TwoPart (ordinary : Bool) (C : ℝ) (S x : ℕ) : Prop :=
  ∃ a b y e i j f, Trace x a b y e ∧ Trace y i j 1 f ∧
    (ordinary → e = 0) ∧ (a:ℝ)+b ≤ C*log x ∧ i+j ≤ S

theorem TwoPart.cost {x S : ℕ} {ordinary : Bool} {C : ℝ} (hx : 0 < x)
    (p : TwoPart ordinary C S x) :
    (tau x:ℝ) ≤ C*log x + S := by
  obtain ⟨a,b,y,e,i,j,f,q,r,_,h,h'⟩ := p
  have ht := Nat.cast_le (α := ℝ) |>.mpr (tau_le hx ((q.append r).steps hx))
  push_cast at ht
  have hs : (i:ℝ)+j ≤ S := by exact_mod_cast h'
  linarith only [ht,h,hs]

/-- One successful block. The buffer D absorbs its offset and bounds
the reciprocal of its slope. -/
def Block (ordinary : Bool) (C : ℝ) (D x : ℕ) : Prop :=
  ∃ a b y e, Mark x a b y e ∧ (ordinary → e = 0) ∧
    slope a b ≤ 1/2 ∧ 1 ≤ slope a b*D ∧ a < D ∧
    (a:ℝ)+b ≤ C*(-log (slope a b))

/-- A sequence of successful blocks with ideal endpoint at least one. -/
def Journey (ordinary : Bool) (C : ℝ) (x y : ℕ) : Prop :=
  ∃ a b e, Mark x a b y e ∧ (ordinary → e = 0) ∧
    1 ≤ slope a b*x ∧ (a:ℝ)+b ≤ C*(-log (slope a b))

theorem Journey.nil {ordinary : Bool} {C : ℝ} {x : ℕ} (hx : 0 < x) :
    Journey ordinary C x x := by
  refine ⟨0,0,0,.nil _,fun _ => rfl,?_,?_⟩
  · simpa using (by exact_mod_cast hx : (1:ℝ) ≤ x)
  simp

theorem journey_cost {x a b : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (h : 1 ≤ slope a b*x) (ht : (a:ℝ)+b ≤ C*(-log (slope a b))) :
    (a:ℝ)+b ≤ C*log x := by
  have hx : 0 < (x:ℝ) := by
    by_contra! hn
    linarith only [h,mul_nonpos_of_nonneg_of_nonpos (slope_pos a b).le hn]
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ hc
  have h' := log_nonneg h
  rw [log_mul (slope_pos a b).ne' hx.ne'] at h'
  linarith

theorem journey_extend {x a b y e D : ℕ} {ordinary : Bool} {C : ℝ}
    (p : Mark x a b y e) (hp : ordinary → e = 0)
    (ht : (a:ℝ)+b ≤ C*(-log (slope a b))) (ha : a ≤ D) (hy : 2*D ≤ y)
    (s : Block ordinary C D y) :
    ∃ z < y, Journey ordinary C x z := by
  obtain ⟨i,j,z,f,q,hq,hs,hf,hi,hc⟩ := s
  have hi' : (i:ℝ) < D := Nat.cast_lt.mpr hi
  have hy' : 2*(D:ℝ) ≤ y := by exact_mod_cast hy
  have ha' : (a:ℝ) ≤ D := Nat.cast_le.mpr ha
  refine ⟨z,?_,a+i,b+j,e+f,p.append q,fun h => by rw [hp h,hq h,Nat.zero_add],?_,?_⟩
  · apply Nat.cast_lt (α := ℝ) |>.mp
    linarith only [q.upper,hi',hy',mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) y)]
  · have hh : (D:ℝ) ≤ slope a b*x := by linarith only [p.upper,ha',hy']
    rw [slope_add]
    linarith only [hf,mul_le_mul_of_nonneg_left hh (slope_pos i j).le]
  · rw [slope_add,log_mul (slope_pos a b).ne' (slope_pos i j).ne']
    push_cast
    linarith only [ht,hc]

/-- The first failure of the block strategy must occur at a mark.
The use of the least attainable y avoids choosing a particular policy. -/
theorem twoPart_of_not_hit {x T D S : ℕ} {ordinary : Bool} {C : ℝ}
    {B : ℕ → Prop} (hc : 0 ≤ C)
    (step : ∀ y, ¬ B y → Block ordinary C D y)
    (finish : ∀ y, 0 < y → y < 2*D → Within y 1 S)
    (hx : 0 < x) (ht : ⌊C*log x⌋₊ ≤ T) (hd : T ≤ D)
    (good : ¬ Hit B T D x) : TwoPart ordinary C S x := by
  have hex : ∃ y, Journey ordinary C x y := ⟨x,.nil hx⟩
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
  exact ⟨a,b,y,e,i,j,f,p.path,pf,hp,cost,hq⟩

theorem mass_twoPart {N D S : ℕ} {ordinary : Bool} {C r : ℝ}
    {B : ℕ → Prop} (hc : 0 ≤ C)
    (step : ∀ y, ¬ B y → Block ordinary C D y)
    (finish : ∀ y, 0 < y → y < 2*D → Within y 1 S)
    (hD : 0 < D) (ht : ⌊C*log N⌋₊ ≤ D) (hr : 0 ≤ r)
    (hB : ∀ M : ℕ, mass M B ≤ ((M:ℝ)+D)*r) :
    mass N (fun x => 0 < x ∧ ¬ TwoPart ordinary C S x) ≤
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
  exact h.2 (twoPart_of_not_hit hc step finish h.1
    (Nat.floor_mono (mul_le_mul_of_nonneg_left hm hc)) ht hg)

end Bounds.Density
