import Bounds.SpeedCanonicalCode

/-! Check a finite automaton with integer potential. Each state
retains some suffix of the word read so far. An edge can forget as
much of that suffix as it likes. A zero potential requires an explicit
witness that this suffix is not maximal in its affine class. -/

namespace Bounds.SpeedCanonical

structure Row where
  k : ℕ
  w : ℕ
  h : ℕ
  d : ℕ
  u : ℕ
  deriving Inhabited

/-- Weights of D and U, with a shared denominator. -/
structure Pair where
  d : ℕ
  u : ℕ
  s : ℕ

abbrev Table := Array Row

def atRow (r : Table) (i : ℕ) : Row := r[i]?.getD default

def Row.edge (p : Row) (e : ℕ) := if e = 1 then p.u else p.d

def links (r : Table) (p : Row) (e : ℕ) : Bool :=
  let j := p.edge e
  let q := atRow r j
  j < r.size && q.k ≤ p.k+1 && (2*p.w + e) % (2^q.k) == q.w

def checkRow (r : Table) (a : Pair) (p : Row) : Bool :=
  if p.h = 0 then
    p.w < p.d && p.d < 2^p.k && decide (code p.k p.w = code p.k p.d)
  else
    links r p 0 && links r p 1 &&
      a.d*(atRow r p.d).h + a.u*(atRow r p.u).h ≤ a.s*p.h

def check (r : Table) (a : Pair) : Bool :=
  0 < r.size && (atRow r 0).k == 0 && (atRow r 0).w == 0 &&
    (List.range r.size).all (fun i => checkRow r a (atRow r i))

variable {r : Table} {p : Pair} {n i w e : ℕ}

def Compatible (r : Table) (n w i : ℕ) :=
  i < r.size ∧ Ends n w (atRow r i).k (atRow r i).w

theorem check_entry (h : check r p = true) (hi : i < r.size) :
    checkRow r p (atRow r i) = true := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  exact h.2 i hi

theorem positive (h : check r p = true) (g : Good n w) (hi : Compatible r n w i) :
    0 < (atRow r i).h := by
  have t := check_entry h hi.1
  by_contra! hz
  simp only [checkRow,if_pos (Nat.eq_zero_of_le_zero hz),Bool.and_eq_true,decide_eq_true_eq] at t
  have := (g.tail hi.2).2 _ t.1.2 t.2.symm
  exact (not_lt_of_ge this) t.1.1

theorem edges (h : check r p = true) (g : Good n w) (hi : Compatible r n w i) :
    let q := atRow r i
    (links r q 0 = true ∧ links r q 1 = true) ∧
      p.d*(atRow r q.d).h + p.u*(atRow r q.u).h ≤ p.s*q.h := by
  simpa only [checkRow,if_neg (positive h g hi).ne',Bool.and_eq_true,decide_eq_true_eq]
    using check_entry h hi.1

theorem follow (hi : Compatible r n w i) (he : e < 2)
    (hl : links r (atRow r i) e = true) :
    Compatible r (n+1) (2*w+e) ((atRow r i).edge e) := by
  simp only [links,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hl
  have t := Nat.mod_add_div (2*(atRow r i).w+e) (2^(atRow r ((atRow r i).edge e)).k)
  rw [hl.2,add_comm] at t
  exact ⟨hl.1.1,(hi.2.extend he).trans
    ⟨hl.1.2,hl.2 ▸ Nat.mod_lt _ (by positivity),_,t.symm⟩⟩

def index (r : Table) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,w => (atRow r (index r n (w/2))).edge (w%2)

theorem index_snoc (r : Table) (n w : ℕ) (he : e < 2) :
    index r (n+1) (2*w+e) = (atRow r (index r n w)).edge e := by
  rw [index,show (2*w+e)/2 = w by omega,show (2*w+e)%2 = e by omega]

theorem track (h : check r p = true) (g : Good n w) :
    Compatible r n w (index r n w) := by
  induction n generalizing w with
  | zero =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    refine ⟨h.1.1.1,?_⟩
    rw [index,h.1.1.2,h.1.2]
    exact ⟨le_rfl,by decide,w,by simp⟩
  | succ n ih =>
    obtain ⟨w,e,he,rfl⟩ : ∃ t e, e < 2 ∧ w = 2*t+e := ⟨w/2,w%2,by omega,by omega⟩
    have g' := g.init he
    have hi := ih g'
    rw [index_snoc r _ _ he]
    apply follow hi he
    have := (edges h g' hi).1
    rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
    · exact this.1
    · exact this.2

end Bounds.SpeedCanonical
