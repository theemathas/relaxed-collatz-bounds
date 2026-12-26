import Bounds.DensityPotential
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A finite integral potential gives an explicit speed certificate.
The search runs in Lean. Soundness uses only the final row checks. -/

namespace Bounds.Density.Drift
open RelaxedCollatz Real Finset

/-- The periodic continuation of the proposed potential. -/
def val (k : ℕ) (V : Array ℕ) (x : ℕ) : ℕ :=
  V[x % 2^(k+1)]?.getD 0

def row (k S P : ℕ) (V : Array ℕ) (x : ℕ) : Bool :=
  let f := val k V
  decide (S + f (3*x+1) ≤ f x) ||
    (decide (x%2 = 0) &&
      decide (f (x/2) + f (x/2+2^k) ≤ 2*f x + 2*P))

/-- Check two periods so that each individual output of a halving
is unchanged by reduction. -/
def test (k S P : ℕ) (V : Array ℕ) : Bool :=
  (List.range (2*2^(k+1))).all (row k S P V)

theorem val_shift (k : ℕ) (V : Array ℕ) (x j : ℕ) :
    val k V (x+2^(k+1)*j) = val k V x := by
  simp [val,Nat.add_mul_mod_self_left]

theorem test_sound {k S P : ℕ} {V : Array ℕ} (h : test k S P V = true) :
    Potential k S P (val k V) := by
  intro x
  let n := 2^(k+1)
  have hn : 0 < 2*n := by unfold n; positivity
  let u := x%(2*n)
  let t := x/(2*n)
  have hc := List.all_eq_true.mp h u (List.mem_range.mpr (Nat.mod_lt _ hn))
  simp only [row,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hx : x=u+2*n*t := (Nat.mod_add_div x (2*n)).symm
  have h0 : val k V x = val k V u := by
    conv_lhs => rw [hx, show u+2*n*t=u+n*(2*t) by ring]
    exact val_shift _ _ _ _
  rcases hc with h | ⟨he,h⟩
  · left
    rw [h0, show 3*x+1=3*u+1+n*(6*t) by rw [hx]; ring]
    exact (val_shift k V _ _).symm ▸ h
  right
  have hy : x=2*(u/2+n*t) := by
    rw [hx]
    have he' : u=2*(u/2) := by omega
    linarith
  refine ⟨u/2+n*t,hy,?_⟩
  rw [h0,show u/2+n*t+2^k=u/2+2^k+n*t by ring]
  unfold n
  rw [val_shift,val_shift]
  exact h

def iterate (n S : ℕ) (v : Array ℕ) : Array ℕ := Id.run do
  let mut w := Array.replicate n 0
  for i in [:n/2] do
    w := w.set! (2*i) ((v[i]! + v[i+n/2]! + 1)/2)
  for _ in [:5] do
    for i in [:n/2] do
      let alt := 2*S+w[(18*i+4)%n]!
      if alt < w[2*i]! then w := w.set! (2*i) alt
  for i in [:n/2] do
    w := w.set! (2*i+1) (S+w[(6*i+4)%n]!)
  return w

def candidate (k S : ℕ) : Array ℕ := Id.run do
  let n := 2^(k+1)
  let mut v := Array.replicate n 0
  for _ in [:65] do v := iterate n S v
  return v

theorem verified : test 17 1048576 418282 (candidate 17 1048576) = true := by
  native_decide

end Bounds.Density.Drift
