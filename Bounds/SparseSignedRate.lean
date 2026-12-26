import Bounds.SparseSignedSmall

/-!
A reusable transfer for bounds of the form
log₂(L) * length^e ≤ C * F(L).
Linear-cost prefixes and suffixes may be absorbed and a one-bit
increase in the height budget may cost a constant factor.
-/

namespace Bounds.Signed

structure Shape (e : ℕ) (F : ℕ → ℕ) where
  A : ℕ
  B : ℕ
  linear : ∀ L, Nat.log 2 L * (L+1)^e ≤ A * F L
  grow : ∀ L, 0 < L → F (L+1) ≤ B * F L

def Fast (e : ℕ) (F : ℕ → ℕ) (C L n : ℕ) : Prop :=
  Nat.log 2 L * n^e ≤ C * F L

def Budget (e : ℕ) (F : ℕ → ℕ) (c : ℤ) (C : ℕ) : Prop :=
  ∀ {L x y}, Path c x y → Fits L x → Fits L y →
    ∃ a b, Counted c x a b y ∧ Fast e F C L (a+b)

variable {e k L n m C D : ℕ} {F : ℕ → ℕ} {c : ℤ}

theorem Fast.mono (p : Fast e F C L n) (h : C ≤ D) : Fast e F D L n :=
  le_trans p (Nat.mul_le_mul_right _ h)

theorem Fast.add (p : Fast e F C L n) (q : Fast e F D L m) :
    Fast e F (2^e*(C+D)) L (n+m) := by
  unfold Fast at *
  have h : (n+m)^e ≤ 2^e*(n^e+m^e) := by
    rcases le_total n m with h|h
    · apply (Nat.pow_le_pow_left (by omega : n+m ≤ 2*m) e).trans
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left ..)
    · apply (Nat.pow_le_pow_left (by omega : n+m ≤ 2*n) e).trans
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  calc
    _ ≤ Nat.log 2 L * (2^e*(n^e+m^e)) := Nat.mul_le_mul_left _ h
    _ = 2^e*(Nat.log 2 L*n^e+Nat.log 2 L*m^e) := by ring
    _ ≤ 2^e*(C*F L + D*F L) := Nat.mul_le_mul_left _ (Nat.add_le_add p q)
    _ = _ := by ring

namespace Shape

def short (r : Shape e F) (k : ℕ) := r.A*(k+3)^e

theorem quick (r : Shape e F) (h : n ≤ 2*L+k+1) : Fast e F (r.short k) L n := by
  have h' : n ≤ (k+3)*(L+1) := by rw [Nat.mul_succ,Nat.add_mul]; omega
  unfold Fast short
  calc
    _ ≤ Nat.log 2 L * ((k+3)*(L+1))^e :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h' e)
    _ = (k+3)^e*(Nat.log 2 L*(L+1)^e) := by rw [mul_pow]; ring
    _ ≤ (k+3)^e*(r.A*F L) := Nat.mul_le_mul_left _ (r.linear L)
    _ = _ := by ring

theorem shift (r : Shape e F) (p : Fast e F C (L+k) n) :
    Fast e F (C*r.B^k) L n := by
  by_cases h : L = 0
  · simp [Fast,h]
  have growk (j : ℕ) : F (L+j) ≤ r.B^j * F L := by
    induction j with
    | zero => simp
    | succ j ih =>
      apply (r.grow (L+j) (by omega)).trans
      rw [pow_succ',Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ih
  unfold Fast at *
  calc
    _ ≤ Nat.log 2 (L+k)*n^e :=
      Nat.mul_le_mul_right _ (Nat.log_mono_right (Nat.le_add_right _ _))
    _ ≤ C * F (L+k) := p
    _ ≤ C * (r.B^k*F L) := Nat.mul_le_mul_left _ (growk k)
    _ = _ := (Nat.mul_assoc ..).symm

def joint (r : Shape e F) (C k : ℕ) := 2^e*(C*r.B^k+r.short k)

theorem joint_left (r : Shape e F) (C k : ℕ) : C*r.B^k ≤ r.joint C k :=
  (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^e))

theorem joint_right (r : Shape e F) (C k : ℕ) : r.short k ≤ r.joint C k :=
  (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^e))

theorem twice (r : Shape e F) (h : Budget e F c C) :
    Budget e F (2*c) (r.joint C ((2*c).natAbs+1)) := by
  intro L x y p hx hy
  let k := (2*c).natAbs+1
  by_cases he : x%2 = 0
  swap
  · obtain ⟨_,q⟩ := p.odd_tail he
    obtain ⟨_,a,t,ha⟩ := up_size q hy
    exact ⟨a,0,t,(r.quick (k:=k) (by unfold k; omega)).mono (r.joint_right C k)⟩
  let u := x/2
  have hu : x = 2*u := by unfold u; omega
  have hU : Fits (L+k) u := by
    have hp := p.start
    have h' : Fits L (2*u) := hu ▸ hx
    exact (h'.div (by omega) (by decide)).mono (by omega)
  rcases p.even_split u hu with ⟨v,hv,q⟩ | ⟨z,i,q,t⟩
  · have hV : Fits (L+k) v := ((show Fits L (2*v) from hv ▸ hy).div q.finish
      (by decide)).mono (by omega)
    obtain ⟨a,b,g,cost⟩ := h q hU hV
    rw [hu,hv]
    exact ⟨a,b,g.scale 2 (by decide),(r.shift cost).mono (r.joint_left C k)⟩
  · obtain ⟨hz,j,g,hj⟩ := up_size t hy
    obtain ⟨a,b,f,cost⟩ := h q hU hz
    have pre := (f.scale 2 (by decide)).append (Counted.down g)
    rw [hu]
    refine ⟨_,_,pre,?_⟩
    rw [show a+j+(b+(0+1)) = (a+b)+(j+1) by omega]
    exact (r.shift cost).add (r.quick (k:=k) (by unfold k; omega))

theorem triple (r : Shape e F) (h : Budget e F c C) :
    Budget e F (3*c) (r.joint C (c.natAbs+1)) := by
  intro L x y p hx hy
  let k := c.natAbs+1
  rcases p.triple_split with ⟨b,q⟩ | ⟨z,v,b,q,hv,t⟩
  · have hb := (down_size q hx).1
    exact ⟨0,b,q,(r.quick (k:=k) (by omega)).mono (r.joint_right C k)⟩
  · obtain ⟨hb,hle⟩ := down_size q hx
    have hz : Fits L z := hle.trans_lt hx
    have hU : Fits (L+k) (z+c) := hz.plus q.path.finish c
    have hV : Fits (L+k) v := ((show Fits L (3*v) from hv ▸ hy).div t.finish
      (by decide)).mono (by omega)
    obtain ⟨i,j,g,cost⟩ := h t hU hV
    have post : Counted (3*c) z (i+1) j y := by
      apply Counted.up q.path.finish
      rw [hv,← mul_add]
      exact g.scale 3 (by decide)
    refine ⟨_,_,q.append post,?_⟩
    rw [show 0+(i+1)+(b+j) = (i+j)+(b+1) by omega]
    exact (r.shift cost).add (r.quick (by omega))

end Shape
end Bounds.Signed
