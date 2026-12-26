import Bounds.DensityCount

/-! Projection through every possible record. Count all source
integers simultaneously without assuming any equidistribution
of the integer actually chosen by the trajectory. -/

noncomputable section
namespace Bounds.Density
open RelaxedCollatz Real Finset
open scoped Classical

def AtSlope (B : ℕ → Prop) (T D : ℕ) (s : ℝ) (x : ℕ) : Prop :=
  ∃ y : ℕ, 2*D ≤ y ∧ B y ∧ s*x ≤ y ∧ (y:ℝ) ≤ s*x+T

/-- A mark of at most T steps reaches a bad input of size at least 2D. -/
def Hit (B : ℕ → Prop) (T D x : ℕ) : Prop :=
  ∃ a b y e, Mark x a b y e ∧ a+b ≤ T ∧ 2*D ≤ y ∧ B y

theorem fibre_slope {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) (N T y : ℕ) :
    mass N (fun x => s*x ≤ y ∧ (y:ℝ) ≤ s*x+T) ≤ ((T:ℝ)+1)/s := by
  have f := mass_width (N := N) (P := fun x => s*x ≤ y ∧ (y:ℝ) ≤ s*x+T)
    (d := (T:ℝ)/s) (by positivity)
  have h : mass N (fun x => s*x ≤ y ∧ (y:ℝ) ≤ s*x+T) ≤ (T:ℝ)/s+1 := by
    apply f
    intro i j hi hj
    rw [← sub_le_iff_le_add', le_div_iff₀ hs]
    linarith only [hi.2,hj.1]
  apply h.trans
  conv_lhs => rhs; rw [← div_self hs.ne']
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hs.le

theorem mass_atSlope {B : ℕ → Prop} {T D N : ℕ} {s r : ℝ}
    (hs : 0 < s) (hu : s ≤ 1) (hD : 0 < D) (hT : T ≤ D)
    (hr : 0 ≤ r) (hB : ∀ M : ℕ, mass M B ≤ ((M:ℝ)+D)*r) :
    mass N (AtSlope B T D s) ≤ 4*N*(T+1 : ℝ)*r := by
  by_cases h : (D:ℝ) ≤ s*N
  · let M := ⌈2*s*N⌉₊
    have hn : (T:ℝ) ≤ s*N := (Nat.cast_le.mpr hT).trans h
    have hm : (M:ℝ) < 2*s*N+1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1:ℝ) ≤ D := by exact_mod_cast hD
    have hb : mass M B ≤ 4*s*N*r :=
      (hB M).trans (mul_le_mul_of_nonneg_right (by linarith) hr)
    apply (mass_fibres (M := M) (B := B)
      (fun y x => s*x ≤ y ∧ (y:ℝ) ≤ s*x+T) ?_ (fun y _ => fibre_slope hs hu N T y)).trans
    · apply le_trans (mul_le_mul_of_nonneg_right hb (by positivity))
      exact le_of_eq (by field_simp)
    intro x hx hx'
    obtain ⟨y,_,hy,hl,hu'⟩ := hx'
    refine ⟨y,Nat.lt_ceil.mpr ?_,hy,hl,hu'⟩
    have hn' := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hx) hs
    linarith
  rw [mass_zero]
  · positivity
  intro x hx hx'
  obtain ⟨y,hy,_,_,hu'⟩ := hx'
  have hn' := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hx) hs
  have h' : 2*(D:ℝ) ≤ y := by exact_mod_cast hy
  have ht' : (T:ℝ) ≤ D := Nat.cast_le.mpr hT
  linarith

/-- The transfer loses at most a cubic factor in the operation budget. -/
theorem mass_hit {B : ℕ → Prop} {T D N : ℕ} {r : ℝ}
    (hD : 0 < D) (hT : T ≤ D) (hr : 0 ≤ r)
    (hB : ∀ M : ℕ, mass M B ≤ ((M:ℝ)+D)*r) :
    mass N (Hit B T D) ≤ 4*N*((T:ℝ)+1)^3*r := by
  let Q (a b x : ℕ) := slope a b ≤ 1 ∧ AtSlope B T D (slope a b) x
  have hQ (a b : ℕ) : mass N (Q a b) ≤ 4*N*((T:ℝ)+1)*r := by
    by_cases h : slope a b ≤ 1
    · simpa [Q,h] using mass_atSlope (N := N) (slope_pos a b) h hD hT hr hB
    rw [mass_zero (fun _ _ hp => h hp.1)]
    positivity
  apply (mass_bind (H := T+1) (fun a x => ∃ b < T+1, Q a b x) ?_
    (fun a _ => mass_bind (Q a) (fun _ _ h => h) (fun b _ => hQ a b))).trans
  · push_cast
    exact le_of_eq (by ring)
  intro x _ hx
  obtain ⟨a,b,y,e,m,ht,hy,hb⟩ := hx
  have ha : (a:ℝ) ≤ T := Nat.cast_le.mpr (by omega)
  exact ⟨a,by omega,b,by omega,m.contract,y,hy,hb,m.path.lower,
    m.upper.trans (add_le_add_right ha _)⟩

end Bounds.Density
