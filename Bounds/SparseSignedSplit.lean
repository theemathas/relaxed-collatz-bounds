import Bounds.SparseSignedRun

/-!
Structural decompositions at factors two and three of the signed
constant. We only split at a parity change or the first up step.
All reconstruction lemmas preserve positivity and count each edge.
-/

namespace Bounds.Signed

variable {c x y : ℤ} {a b : ℕ}

theorem Path.finish (p : Path c x y) : 0 < y := by
  induction p <;> assumption

theorem Counted.scale (p : Counted c x a b y) (d : ℤ) (hd : 0 < d) :
    Counted (d*c) (d*x) a b (d*y) := by
  induction p with
  | nil h => exact .nil (mul_pos hd h)
  | @up x y a b h p ih =>
    refine .up (mul_pos hd h) ?_
    rwa [show 3*(d*x)+d*c = d*(3*x+c) by ring]
  | @down x y a b p ih =>
    rw [show d*(2*x) = 2*(d*x) by ring]
    exact .down ih

theorem Counted.congruent (p : Counted c x a b y) : c ∣ 2^b*y-3^a*x := by
  induction p with
  | nil => simp
  | @up x y a b _ _ ih =>
    obtain ⟨t,h⟩ := ih
    refine ⟨t+3^a,?_⟩
    rw [pow_succ]
    linear_combination h
  | @down x y a b _ ih =>
    obtain ⟨t,h⟩ := ih
    refine ⟨2*t,?_⟩
    rw [pow_succ]
    linear_combination 2*h

theorem Counted.down_only (p : Counted c x a b y) (ha : a = 0) : x = 2^b*y := by
  induction p with
  | nil => simp
  | up => omega
  | @down x y a b p ih =>
    rw [pow_succ',mul_assoc]
    exact congrArg (2*·) (ih ha)

theorem Counted.up_only (p : Counted c x a b y) (hb : b = 0) :
    2*y+c = 3^a*(2*x+c) := by
  induction p with
  | nil => simp
  | @up x y a b _ p ih =>
    rw [ih hb,pow_succ]
    ring
  | down => omega

theorem Counted.pure (p : Counted c x a b y) (hc : c%3 ≠ 0)
    (hy : 3 ∣ y) : 3 ∣ x ∧ a = 0 := by
  induction p with
  | nil => exact ⟨hy,rfl⟩
  | up _ _ ih => have := ih hy; omega
  | down _ ih => have := ih hy; omega

/-- At or below the fixed point, remove stationary up steps. -/
theorem Path.low (p : Path c x y) (hx : 2*x+c ≤ 0) :
    ∃ a b, Counted c x a b y ∧ ((a+b:ℕ):ℤ) ≤ x := by
  induction p with
  | nil h => exact ⟨0,0,.nil h,by omega⟩
  | @up x y h p ih =>
    obtain ⟨a,b,q,hq⟩ := ih (by omega)
    by_cases he : 3*x+c = x
    · rw [he] at q
      exact ⟨a,b,q,by omega⟩
    · exact ⟨_,_,.up h q,by omega⟩
  | @down x y p ih =>
    have h := p.start
    obtain ⟨a,b,q,hq⟩ := ih (by omega)
    exact ⟨_,_,.down q,by omega⟩

theorem Path.odd_tail (p : Path (2*c) x y) (hx : x%2 ≠ 0) :
    ∃ a, Counted (2*c) x a 0 y := by
  generalize hd : 2*c = d at p ⊢
  induction p with
  | nil h => exact ⟨0,.nil h⟩
  | up h _ ih =>
    obtain ⟨a,q⟩ := ih (by omega)
    exact ⟨_,.up h q⟩
  | down => omega

/-- An even initial segment can be divided by two. If a halving
exits that segment, the rest of the path consists only of up steps. -/
theorem Path.even_split (p : Path (2*c) x y) :
    ∀ u, x = 2*u →
      (∃ v, y = 2*v ∧ Path c u v) ∨
      (∃ z a, Path c u z ∧ Counted (2*c) z a 0 y) := by
  generalize hd : 2*c = d at p ⊢
  induction p with
  | @nil x h =>
    intro u hu
    exact .inl ⟨u,hu,.nil (by omega)⟩
  | @up x y h p ih =>
    intro u hu
    rcases ih (3*u+c) (by omega) with ⟨v,hv,q⟩ | ⟨z,a,q,t⟩
    · exact .inl ⟨v,hv,.up (by omega) q⟩
    · exact .inr ⟨z,a,.up (by omega) q,t⟩
  | @down x y p ih =>
    intro u hu
    have hu' : u = x := by omega
    subst u
    by_cases he : x%2 = 0
    · rcases ih (x/2) (by omega) with ⟨v,hv,q⟩ | ⟨z,a,q,t⟩
      · exact .inl ⟨v,hv,by simpa only [show 2*(x/2) = x by omega] using Path.down q⟩
      · exact .inr ⟨z,a,by simpa only [show 2*(x/2) = x by omega] using Path.down q,t⟩
    · subst d
      obtain ⟨a,t⟩ := p.odd_tail he
      exact .inr ⟨x,a,.nil p.start,t⟩

theorem Path.div_three (p : Path (3*c) x y) :
    ∀ u, x = 3*u → ∃ v, y = 3*v ∧ Path c u v := by
  generalize hd : 3*c = d at p
  induction p with
  | @nil x h =>
    intro u hu
    exact ⟨u,hu,.nil (by omega)⟩
  | @up x y h p ih =>
    intro u hu
    obtain ⟨v,hv,q⟩ := ih (3*u+c) (by omega)
    exact ⟨v,hv,.up (by omega) q⟩
  | @down x y p ih =>
    intro u hu
    obtain ⟨v,hv,q⟩ := ih (x/3) (by omega)
    rw [show u = 2*(x/3) by omega]
    exact ⟨v,hv,.down q⟩

/-- A first up step enters the multiples of three permanently. -/
theorem Path.triple_split (p : Path (3*c) x y) :
    (∃ b, Counted (3*c) x 0 b y) ∨
    (∃ z v b, Counted (3*c) x 0 b z ∧ y = 3*v ∧ Path c (z+c) v) := by
  generalize hd : 3*c = d at p ⊢
  induction p with
  | nil h => exact .inl ⟨0,.nil h⟩
  | @up x y h p _ =>
    subst d
    obtain ⟨v,hv,q⟩ := p.div_three (x+c) (by omega)
    exact .inr ⟨x,v,0,.nil h,hv,q⟩
  | @down x y p ih =>
    rcases ih with ⟨b,q⟩ | ⟨z,v,b,q,hv,r⟩
    · exact .inl ⟨_,.down q⟩
    · exact .inr ⟨z,v,_,.down q,hv,r⟩

end Bounds.Signed
