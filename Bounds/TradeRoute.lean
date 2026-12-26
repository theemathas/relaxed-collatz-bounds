import Bounds.Trade
import Bounds.DensityParity

/-! Number all operations, including both halves of an ordinary shortcut.
An efficient path is simple and inherits efficiency on all subintervals. -/

namespace Bounds.Trade
open Density

variable {x a b y e i j l h u v f z : ℕ}

structure Record where
  val : ℕ → ℕ
  up : ℕ → ℕ
  down : ℕ → ℕ
  exc : ℕ → ℕ

def Segment (d : Record) (i j a b e : ℕ) : Prop :=
  Trace (d.val i) a b (d.val j) e ∧ i+a+b = j ∧
  d.up i + a = d.up j ∧ d.down i + b = d.down j ∧ d.exc i + e = d.exc j

structure Route (d : Record) (x a b y e : ℕ) : Prop where
  init : d.val 0 = x ∧ d.up 0 = 0 ∧ d.down 0 = 0 ∧ d.exc 0 = 0
  final : d.val (a+b) = y ∧ d.up (a+b) = a ∧ d.down (a+b) = b ∧ d.exc (a+b) = e
  slice : ∀ i j, i ≤ j → j ≤ a+b → ∃ u v f, Segment d i j u v f

variable {d : Record}

def Record.cons (d : Record) (x u v f : ℕ) : Record where
  val := fun i => match i with
    | 0 => x
    | j+1 => d.val j
  up := fun i => match i with
    | 0 => 0
    | j+1 => u+d.up j
  down := fun i => match i with
    | 0 => 0
    | j+1 => v+d.down j
  exc := fun i => match i with
    | 0 => 0
    | j+1 => f+d.exc j

theorem Route.cons (r : Route d z a b y e) (p : Trace x u v z f) (ht : u+v=1) :
    Route (d.cons x u v f) x (u+a) (v+b) y (f+e) := by
  constructor
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · rw [show u+a+(v+b)=a+b+1 by omega]
    simp [Record.cons,r.final.1,r.final.2.1,r.final.2.2.1,r.final.2.2.2]
  intro i j hi hj
  cases j with
  | zero =>
    have : i=0 := by omega
    subst i
    exact ⟨0,0,0,.nil _,rfl,rfl,rfl,rfl⟩
  | succ j =>
    cases i with
    | zero =>
      obtain ⟨l,m,k,q,hq,hl,hm,hk⟩ := r.slice 0 j (by omega) (by omega)
      obtain ⟨hv,ha,hb,he⟩ := r.init
      rw [hv] at q
      refine ⟨_,_,_,p.append q,by omega,?_,?_,?_⟩ <;> simp only [Record.cons] <;> omega
    | succ i =>
      obtain ⟨l,m,k,q,hq,hl,hm,hk⟩ := r.slice i j (by omega) (by omega)
      refine ⟨_,_,_,q,by omega,?_,?_,?_⟩ <;> simp only [Record.cons] <;> omega

theorem record (p : Trace x a b y e) : ∃ d, Route d x a b y e := by
  induction p with
  | nil x =>
    refine ⟨⟨fun _ => x,fun _ => 0,fun _ => 0,fun _ => 0⟩,⟨rfl,rfl,rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl⟩,?_⟩
    intro i j hi hj
    exact ⟨0,0,0,.nil _,by omega,rfl,rfl,rfl⟩
  | @up x a b y e p ih =>
    obtain ⟨d,r⟩ := ih
    rw [Nat.add_comm a,Nat.add_comm e]
    have t := r.cons (x:=x) (.up (.nil _)) rfl
    simp only [zero_add] at t
    exact ⟨_,t⟩
  | @down x a b y e p ih =>
    obtain ⟨d,r⟩ := ih
    rw [Nat.add_comm b]
    have t := r.cons (.down (.nil _)) rfl
    simp only [zero_add] at t
    exact ⟨_,t⟩

theorem Route.pos (r : Route d x a b y e) (hx : 0 < x) (hi : i ≤ a+b) :
    0 < d.val i := by
  obtain ⟨_,_,_,q,_⟩ := r.slice 0 i (by omega) hi
  exact q.pos (by rwa [r.init.1])

theorem Route.efficient (r : Route d x a b y e) (opt : Efficient x a b y e)
    (hi : i ≤ j) (hj : j ≤ a+b) (s : Segment d i j u v f) :
    Efficient (d.val i) u v (d.val j) f := by
  obtain ⟨l,m,k,p,_,hl,hm,hk⟩ := r.slice 0 i (by omega) (by omega)
  obtain ⟨l',m',k',q,_,hl',hm',hk'⟩ := r.slice j (a+b) hj le_rfl
  obtain ⟨hv,ha,hb,he⟩ := r.init
  obtain ⟨hv',ha',hb',he'⟩ := r.final
  obtain ⟨_,_,hu,hw,hf⟩ := s
  rw [hv] at p
  rw [hv'] at q
  apply part p
  apply front q
  rwa [show l+u+l'=a by omega, show m+v+m'=b by omega, show k+f+k'=e by omega]

theorem Route.inj (r : Route d x a b y e) (hx : 0 < x) (opt : Efficient x a b y e)
    (hi : i ≤ a+b) (hj : j ≤ a+b) (he : d.val i = d.val j) : i = j := by
  wlog h : i ≤ j generalizing i j
  · exact (this hj hi he.symm (by omega)).symm
  obtain ⟨_,_,_,s⟩ := r.slice i j h hj
  have t := r.efficient opt h hj s
  obtain ⟨p,hp,_⟩ := s
  rw [← he] at p t
  have := simple p (r.pos hx hi) t
  omega

end Bounds.Trade
