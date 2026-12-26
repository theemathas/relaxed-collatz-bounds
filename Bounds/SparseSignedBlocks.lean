import Bounds.SparseSignedProgram
import Bounds.SparseReverseProfile

/-!
Grouping a linear number of signed decreases. Both directions use
the same expansion and arithmetic interface. A block of m halvings
needs only inputs of bit length at least 4000*P*m.
-/

namespace Bounds.Signed
open RelaxedCollatz
open Bounds.Sparse (Expansion)

variable {c : ℤ} {rev : Bool} {x y z a b i j n J H N J' H' N' P : ℕ}

private theorem join_offsets (hh : 0 < H) (hh' : 0 < H')
    (lo : 1 ≤ H * ratio a b) (hu : ratio a b ≤ H) (hn : a+b ≤ N)
    (p : Expansion J H N (ratio a b*y-x)) (q : Expansion J' H' N' (ratio i j*z-y)) :
    Expansion (J+J') (H*H') (N+N') (ratio (a+i) (b+j)*z-x) := by
  have e : Expansion J' (H*H') (N+N') (ratio a b*(ratio i j*z-y)) := by
    rcases le_total 1 (ratio a b) with h|h
    · exact q.scale hn h hu
    · exact q.scaleDown hn hh lo h
  rw [show ratio (a+i) (b+j)*z-x =
      (ratio a b*y-x)+ratio a b*(ratio i j*z-y) by rw [ratio_append]; ring]
  exact (p.mono (Nat.le_mul_of_pos_right _ hh') (by omega)).add e

theorem Segment.append (p : Segment c rev x y J H N) (q : Segment c rev y z J' H' N')
    (hh : 0 < H) (hh' : 0 < H') :
    Segment c rev x z (J+J') (H*H') (N+N') := by
  obtain ⟨a,b,p,hp,lo,hi,e⟩ := p
  obtain ⟨i,j,q,hq,lo',hi',e'⟩ := q
  refine ⟨a+i,b+j,p.append q,by omega,?_,?_,?_⟩
  · rw [ratio_append,Nat.cast_mul,mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le lo lo'
  · rw [ratio_append,Nat.cast_mul]
    exact mul_le_mul hi hi' (ratio_pos i j).le (by positivity)
  · cases rev with
    | false => exact join_offsets hh hh' lo hi hp e e'
    | true =>
      rw [Nat.add_comm J,Nat.mul_comm H,Nat.add_comm N,Nat.add_comm a,Nat.add_comm b]
      exact join_offsets hh' hh lo' hi' hq e' e

theorem Segment.nil (rev : Bool) (hx : 0 < x) : Segment c rev x x 0 1 0 := by
  refine ⟨0,0,Route.nil rev hx,by decide,by simp [Sparse.ratio_zero],
    by simp [Sparse.ratio_zero],?_⟩
  have he : offset rev x x 0 0 = 0 := by simp [offset,Sparse.ratio_zero]
  rw [he]
  exact Expansion.zero 0 0 (by decide)

theorem Program.iterate (prog : Program c rev P) (t L x : ℕ)
    (hx : Valid c rev x) (hl : t*P ≤ Nat.log 2 x) (hu : Nat.log 2 x ≤ L) :
    ∃ y, Valid c rev y ∧ 4001^t*y ≤ 4000^t*x ∧ x ≤ 2^(t*P)*y ∧
      Segment c rev x y (t*P) (2^(t*P)) (t*P*(L+1)) := by
  induction t generalizing x with
  | zero =>
    refine ⟨x,hx,by simp,by simp,?_⟩
    simpa using (Segment.nil (c:=c) rev hx.pos)
  | succ t ih =>
    rw [Nat.succ_mul t] at hl
    have hP : 2^P ≤ x := Nat.pow_le_of_le_log hx.pos.ne' (by omega)
    obtain ⟨y,hy,hg,he,s⟩ := prog x hx hP
    have hlog := Sparse.Reverse.log_control hx.pos he
    obtain ⟨z,hz,hg',he',s'⟩ := ih y hy (by omega)
      ((Nat.log_mono_right (show y ≤ x by omega)).trans hu)
    refine ⟨z,hz,?_,?_,?_⟩
    · calc
        _ = 4001*(4001^t*z) := by rw [pow_succ',Nat.mul_assoc]
        _ ≤ 4001*(4000^t*y) := Nat.mul_le_mul_left _ hg'
        _ = 4000^t*(4001*y) := Nat.mul_left_comm _ _ _
        _ ≤ 4000^t*(4000*x) := Nat.mul_le_mul_left _ hg
        _ = _ := by rw [pow_succ,Nat.mul_assoc]
    · rw [Nat.succ_mul t,Nat.add_comm _ P,pow_add,Nat.mul_assoc]
      exact he.trans (Nat.mul_le_mul_left _ he')
    · rw [Nat.succ_mul t,Nat.add_comm _ P,pow_add,Nat.add_mul]
      exact (s.weaken le_rfl le_rfl (by positivity)
        (Nat.mul_le_mul_left P (Nat.succ_le_succ hu))).append s' (by positivity) (by positivity)

/-- A Bernoulli inequality, so that no very large power is evaluated. -/
private theorem gain (t : ℕ) : (4000+t)*4000^t ≤ 4000*4001^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      _ = ((4000+t+1)*4000)*4000^t := by rw [pow_succ]; ring
      _ ≤ ((4000+t)*4001)*4000^t := Nat.mul_le_mul_right _ (by omega)
      _ = ((4000+t)*4000^t)*4001 := by ring
      _ ≤ (4000*4001^t)*4001 := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ,Nat.mul_assoc]

private theorem halving {t m x y : ℕ} (ht : 4000 ≤ t)
    (h : 4001^(t*m)*y ≤ 4000^(t*m)*x) : 2^m*y ≤ x := by
  have step : 2*4000^t ≤ 4001^t := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<4000)
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (by omega : 4000*2 ≤ 4000+t)).trans (gain t)
  have hm : 4000^(t*m)*2^m ≤ 4001^(t*m) := by
    rw [pow_mul,pow_mul,Nat.mul_comm,← mul_pow]
    exact Nat.pow_le_pow_left step m
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4000^(t*m))
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right y hm).trans h

def Blocks (c : ℤ) (rev : Bool) (R : ℕ) : Prop :=
  ∀ m x, Valid c rev x → R*m ≤ Nat.log 2 x →
    ∃ y, Valid c rev y ∧ 2^m*y ≤ x ∧ x ≤ 2^(R*m)*y ∧
      Segment c rev x y (R*m) (2^(R*m)) (R*m*(Nat.log 2 x+1))

theorem Program.blocks (prog : Program c rev P) : Blocks c rev (4000*P) := by
  intro m x hx hl
  rw [show 4000*P*m = 4000*m*P by ring] at hl ⊢
  obtain ⟨y,hy,hg,he,p⟩ := prog.iterate (4000*m) _ x hx hl le_rfl
  exact ⟨y,hy,halving le_rfl hg,he,p⟩

end Bounds.Signed
