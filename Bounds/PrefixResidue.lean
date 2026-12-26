import Bounds.ProgressionTest
import Bounds.RothIndex

/-! Project a residue test through any translated progression with
step a product of powers of two and three. -/
noncomputable section
namespace Bounds.Prefix
open Density Finset Progression
open scoped Classical

variable {M R a t h p q B A d x z m : ℕ}

def input (A B d x : ℕ) := d + 2^B*(3^A*x)
def proj (A B d a t x : ℕ) := 3^a*input A B d x / 2^(B+t)

private theorem gap (e : proj A B d a t x % m = proj A B d a t (x+z) % m) :
    ∃ k, Nat.dist (3^(a+A)*z) (2^t*m*k) ≤ 2^t := by
  have h₀ : 3^a*input A B d (x+z) = 3^a*input A B d x+2^B*(3^(a+A)*z) := by
    unfold input
    rw [pow_add]
    ring
  unfold proj at e
  rw [h₀,pow_add] at e
  obtain ⟨k,hk⟩ := floor_gap (by positivity) e
  refine ⟨k,Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2^B)⟩
  rw [←Nat.dist_mul_left,←mul_assoc (2^B) (2^t*m),←mul_assoc (2^B) (2^t)]
  exact hk

theorem block (g : Approx (3^(a+A)) (2^t) (2^h) (2^M) p q) (B d u r : ℕ) :
    mass q (fun x => proj A B d a t (r+x)%2^h = u) ≤ (q:ℝ)*(5/2^h) := by
  let P := fun x => proj A B d a t (r+x)%2^h = u
  have hh (x y : ℕ) (hx : P x) (hy : P y) (hxy : x ≤ y) :
      ∃ k, Nat.dist (3^(a+A)*(y-x)) (2^t*2^h*k) ≤ 2^t := by
    apply gap (B:=B) (d:=d) (x:=r+x)
    rw [show r+x+(y-x) = r+y by omega]
    exact hx.trans hy.symm
  have hb := block_card g (by positivity) (by positivity) P hh
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (q:ℝ)]
  unfold mass
  exact_mod_cast hb

theorem residue (hs : Separate M R) (_hm : 100 ≤ M)
    (ha : a+A ≤ R) (ht : t+h ≤ R) (hh : h ≤ M/20) (hl : 2^t ≤ 3^(a+A)*2^(M-h))
    (B d u : ℕ) :
    mass (2^M) (fun y => proj A B d a t y%2^h = u) ≤
      20*(2:ℝ)^(M-h) := by
  obtain ⟨p,q,g⟩ := choose hs ha ht hh hl
  have hq : 0 < q := lt_of_lt_of_le (by positivity) g.low
  have hl' : (q:ℝ) ≤ 2^M := by exact_mod_cast g.high
  apply (mass_complete (N:=2^M) hq (by positivity) (block g B d u)).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,←mul_div_assoc,div_le_iff₀ (by positivity),
    mul_assoc 20,pow_sub_mul_pow _ (by omega : h ≤ M)]
  linarith only [hl',show (0:ℝ) ≤ 2^M by positivity]

end Bounds.Prefix
