import Bounds.ProgressionGrid

/-! Uniform dyadic residue testing after all forced bits, on every
scale satisfying the separation hypothesis. The bound counts all
source integers without conditioning on a choice of path. -/

noncomputable section
namespace Bounds.Progression
open Density Finset
open scoped Classical

variable {M R a t h p q : ℕ}

theorem block (g : Approx (3^a) (2^t) (2^h) (2^M) p q) (B u r : ℕ) :
    mass q (fun x => value B a t (r+x)%2^h = u) ≤ (q:ℝ)*(5/2^h) := by
  let P := fun x => value B a t (r+x)%2^h = u
  have hh (x y : ℕ) (hx : P x) (hy : P y) (hxy : x ≤ y) :
      ∃ k, Nat.dist (3^a*(y-x)) (2^t*2^h*k) ≤ 2^t := by
    apply value_gap (B:=B) (x:=r+x)
    rw [show r+x+(y-x) = r+y by omega]
    exact hx.trans hy.symm
  have hb := block_card g (by positivity) (by positivity) P hh
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (q:ℝ)]
  unfold mass
  exact_mod_cast hb

theorem residue {M R a t h : ℕ} (hs : Separate M R) (_hm : 100 ≤ M)
    (ha : a ≤ R) (ht : t+h ≤ R) (hh : h ≤ M/20) (hl : 2^t ≤ 3^a*2^(M-h))
    (B u : ℕ) :
    mass (2^M) (fun y => 3^a*(2^B*(y+1)-1)/2^(B+t)%2^h = u) ≤
      20*(2:ℝ)^(M-h) := by
  obtain ⟨p,q,g⟩ := choose hs ha ht hh hl
  have hq : 0 < q := lt_of_lt_of_le (by positivity) g.low
  have hl' : (q:ℝ) ≤ 2^M := by exact_mod_cast g.high
  apply (mass_complete (N:=2^M) hq (by positivity) (block g B u)).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,←mul_div_assoc,div_le_iff₀ (by positivity),
    mul_assoc 20,pow_sub_mul_pow _ (by omega : h ≤ M)]
  linarith only [hl',show (0:ℝ) ≤ 2^M by positivity]

end Bounds.Progression
