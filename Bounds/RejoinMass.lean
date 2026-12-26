import Bounds.RejoinPull
import Bounds.RejoinSum

/-! The conditional cost distribution after specifying an arbitrary
low word. The only dependence on the crossing error is explicit. -/
noncomputable section
namespace Bounds.Rejoin
open Density Speed Finset

variable {n i d s l f t E : ℕ}

def atX (i d x : ℕ) := value (d+2^i*x) (best i d) i

lemma affine (i d x : ℕ) :
    atX i d x = value d (best i d) i + 3^(best i d)*x := by
  unfold atX value
  push_cast
  field_simp

lemma bound_event (hs : s≤n) (i d t l f E : ℕ) :
    mass (2^n) (fun x => Event n t s l f (atX i d x) E) ≤
    (2:ℝ)^42*(2*(120*E+15:ℝ)+1)*low (n-s) (t-s/2) := by
  let a := best i d
  let m := ⌊27*value d a i⌋₊
  have h := count_dvd hs (l+a) (3+a) (m+f) (t-s/2) (120*E+15) (2^42)
    (3^l*value d a i/2^s) (by positivity)
  simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add] at h
  apply le_trans _ h
  apply mass_mono le_rfl
  intro x _ e
  rw [Event,affine] at e
  obtain ⟨hd,z,hz,hu⟩ := e
  have he : 27*(value d a i + 3^a*x) = 27*value d a i + ↑(3^(3+a)*x:ℕ) := by
    push_cast
    rw [pow_add];ring
  have hg : 0 ≤ 27*value d a i := by unfold value; positivity
  rw [he,Nat.floor_add_natCast hg,add_comm ⌊_⌋₊,add_assoc] at hd
  refine ⟨hd,z,hz,?_⟩
  rw [show (3:ℚ)^(l+a)*x/2^s+3^l*value d a i/2^s =
    3^l*(value d a i+3^a*x)/2^s by rw [pow_add];ring]
  exact hu

def toll (E : ℕ) := (27*E+2:ℝ)*(2^42*(2*(120*E+15)+1))

theorem measure (i d n t E : ℕ) :
    mass (2^n) (fun x => Gate n t (atX i d x) E) ≤
      toll E * (1000*low n t) := by
  let P := fun s l f x => Event n t s l f (atX i d x) E
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum n t) (by unfold toll; positivity))
  apply le_trans (mass_union (fun s x => ∃ l < s+4, ∃ f < 27*E+2, P s l f x)
    (fun x _ h => cover (by unfold atX value; positivity) h)) _
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  have hl : s ≤ n := by have := mem_range.mp hs; omega
  have he (l : ℕ) (_ : l < s+4) := mass_bind (H:=27*E+2) (N:=2^n)
    (P:=fun x => ∃ f < 27*E+2, P s l f x) (P s l)
    (fun _ _ e => e) (fun f _ => bound_event hl i d t l f E)
  apply le_trans (mass_bind (fun l x => ∃ f < 27*E+2, P s l f x)
    (fun _ _ e => e) he) _
  unfold toll
  push_cast
  exact le_of_eq (by ring)

end Bounds.Rejoin
