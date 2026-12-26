import Bounds.SparseSignedScale
import Bounds.SparseSignedForward
import Bounds.SparseSignedReverse

/-!
One framework for descending from a signed source or toward a signed
target. The direction bit is true for the inverse construction. Paths
and expansions are always oriented from the actual source to the
actual target.
-/

namespace Bounds.Signed
open RelaxedCollatz
open Bounds.Sparse (cap cap_pos cap_ge_q Expansion)
open Bounds.Sparse.Reverse (size cap_size)

def Valid (c : ℤ) (rev : Bool) (x : ℕ) : Prop :=
  if rev then x%3 ≠ 0 else 0 < x ∧ 0 < 2*(x:ℤ)+c

def Route (c : ℤ) (rev : Bool) (x a b y : ℕ) : Prop :=
  if rev then Counted c y a b x else Counted c x a b y

def offset (rev : Bool) (x y a b : ℕ) : ℚ :=
  if rev then ratio a b*x-y else ratio a b*y-x

def Segment (c : ℤ) (rev : Bool) (x y J H N : ℕ) : Prop :=
  ∃ a b, Route c rev x a b y ∧ a+b ≤ N ∧
    1 ≤ H*ratio a b ∧ ratio a b ≤ H ∧ Expansion J H N (offset rev x y a b)

/-- A single constant P controls thresholds, numbers of terms, ratios,
coefficients, exponents and path lengths. -/
def Program (c : ℤ) (rev : Bool) (P : ℕ) : Prop :=
  ∀ x, Valid c rev x → 2^P ≤ x → ∃ y, Valid c rev y ∧
    4001*y ≤ 4000*x ∧ x ≤ 2^P*y ∧ Segment c rev x y P (2^P) (P*(Nat.log 2 x+1))

variable {c : ℤ} {rev : Bool} {x y a b n J H N K P : ℕ}

theorem Valid.pos (h : Valid c rev x) : 0 < x := by
  cases rev with
  | false => exact (show 0 < x ∧ 0 < 2*(x:ℤ)+c from h).1
  | true => change x%3 ≠ 0 at h; omega

theorem Route.nil (rev : Bool) (hx : 0 < x) : Route c rev x 0 0 x := by
  have h : (0:ℤ) < x := by exact_mod_cast hx
  cases rev <;> exact Counted.nil h

theorem Route.append {i j z : ℕ} (p : Route c rev x a b y) (q : Route c rev y i j z) :
    Route c rev x (a+i) (b+j) z := by
  cases rev <;> simp only [Route,Bool.false_eq_true,if_false,if_true] at *
  · exact p.append q
  · rw [Nat.add_comm a,Nat.add_comm b]
    exact q.append p

theorem Segment.weaken {J' H' N' : ℕ} (p : Segment c rev x y J H N)
    (hj : J ≤ J') (hh : H ≤ H') (hp : 0 < H') (hn : N ≤ N') :
    Segment c rev x y J' H' N' := by
  obtain ⟨a,b,path,hc,hl,hu,e⟩ := p
  have hq : (H:ℚ) ≤ H' := by exact_mod_cast hh
  exact ⟨a,b,path,hc.trans hn,hl.trans (mul_le_mul_of_nonneg_right hq (ratio_pos a b).le),
    hu.trans hq,(e.mono hh hn).weaken hp hj le_rfl⟩

def OneStep (c : ℤ) (rev : Bool) (K : ℕ) : Prop :=
  ∀ x, Valid c rev x → threshold c ≤ x → ∃ y, Valid c rev y ∧
    4001*y ≤ 4000*x ∧ x ≤ 2*cap*y ∧
      Segment c rev x y 51000000 (spread c) (K*(Nat.log 2 x+1))

theorem OneStep.program (p : OneStep c rev K) : ∃ P : ℕ, 0 < P ∧ Program c rev P := by
  let P := threshold c + spread c + K + 51000000
  refine ⟨P,by unfold P; omega,?_⟩
  intro x hx h
  have hP : P ≤ 2^P := Nat.lt_two_pow_self.le
  have ht : threshold c ≤ P := by unfold P; omega
  have hs : spread c ≤ P := by unfold P; omega
  obtain ⟨y,hy,hg,hl,s⟩ := p x hx ((ht.trans hP).trans h)
  exact ⟨y,hy,hg,hl.trans (Nat.mul_le_mul_right _ (((spread_le c).trans hs).trans hP)),
    s.weaken (by unfold P; omega) (hs.trans hP) (by positivity)
      (Nat.mul_le_mul_right _ (by unfold P; omega))⟩

theorem spread_q (c : ℤ) : (cap:ℚ) ≤ spread c := by
  exact_mod_cast (Nat.le_mul_of_pos_left cap (by decide : 0<2)).trans (spread_le c)

/-- The surrogate source X need only exceed 50,000. -/
theorem forward (hc : c.natAbs.Coprime 6) :
    ∃ P : ℕ, 0 < P ∧ Program c false P := by
  obtain ⟨K,_,step⟩ := Forward.descent
  apply OneStep.program (K:=K)
  intro x hx hcut
  let T := K*(Nat.log 2 x+1)
  obtain ⟨X,hX,lift⟩ := binary hc x 50000 T
  obtain ⟨a,b,Y,p,cost,hg,hl,hu,exp⟩ := step lift hx.pos (ten hcut) hX le_rfl
  have hY := Within.pos (n:=T) (x:=X) (y:=Y) ⟨a,b,p,cost⟩ (by omega)
  have hr : 2001/2000 ≤ ratio a b := by
    have h : (2001:ℚ)*Y ≤ 2000*X := by exact_mod_cast hg
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < Y)
    linarith [Sparse.offset_nonneg p (by omega)]
  obtain ⟨z,eq,g⟩ := lift.source hx.pos p (by unfold T; omega)
  have e := exp.mono cap_size le_rfl
  have err := (small e hcut).2
  rw [← eq] at err
  obtain ⟨hz,drop,near⟩ := upper_forward hx.pos hr hu err
  let y := z.toNat
  have hzy : (y:ℤ) = z := Int.toNat_of_nonneg hz.le
  have hp := g hz
  rw [← hzy] at hp drop near eq
  have hw : x ≤ 2*cap*y := by exact_mod_cast near
  have good : Valid c false y := ⟨by unfold y; omega,above_cut hcut hw⟩
  refine ⟨y,good,by exact_mod_cast drop,hw,a,b,hp,cost,?_,hu.trans (spread_q c),?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by linarith [cap_ge_q,spread_q c]) hl
  · change Expansion _ _ _ (ratio a b*y-x)
    rw [Int.cast_natCast] at eq
    rw [eq]
    exact e.zscale c

/-- For a surrogate target Y we additionally ask for a large Y and
one surplus trit so that translating the smaller endpoint preserves
its unit condition. -/
theorem backward (hc : c.natAbs.Coprime 6) :
    ∃ P : ℕ, 0 < P ∧ Program c true P := by
  obtain ⟨K,_,step⟩ := Backward.descent
  apply OneStep.program (K:=K)
  intro y hy hcut
  let T := K*(Nat.log 2 y+1)+1
  obtain ⟨Y,hY,lift⟩ := ternary hc y (max Inverse.limit (threshold c)) T
  obtain ⟨hY₁,hY₂⟩ := max_le_iff.mp hY
  have unit := lift.unit (by unfold T; omega) hy
  obtain ⟨a,b,X,hX,p,cost,hg,_,hl,hu,exp⟩ :=
    step lift hy.pos (ten hcut) hY₁ unit (by unfold T; omega)
  have e := exp.weaken (Nat.mul_pos cap_pos cap_pos) (by decide : 140000 ≤ 51000000) le_rfl
  have hr := reverse_ratio (by unfold Inverse.limit at hY₁; omega) hg (small e hY₂).1
  obtain ⟨z,hz,eq,g⟩ := lift.target hy.pos hc p hX (by unfold T; omega)
  have err := (small e hcut).2
  rw [← eq] at err
  obtain ⟨hpos,drop,near⟩ := upper_reverse hy.pos hl hr err
  let x := z.toNat
  have hxz : (x:ℤ) = z := Int.toNat_of_nonneg hpos.le
  have hp := g hpos
  rw [← hxz] at hp hz drop near eq
  have good : Valid c true x := by change x%3 ≠ 0; omega
  refine ⟨x,good,by exact_mod_cast drop,by exact_mod_cast near,a,b,hp,cost,?_,?_,?_⟩
  · exact hl.trans (mul_le_mul_of_nonneg_right (spread_q c) (ratio_pos a b).le)
  · linarith [cap_ge_q,spread_q c]
  · change Expansion _ _ _ (ratio a b*y-x)
    rw [Int.cast_natCast] at eq
    rw [eq]
    exact e.zscale c

end Bounds.Signed
