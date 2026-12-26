import Bounds.SparseSignedBlocks
import Bounds.Saving

/-! Minimum cost to enter a bounded set, in either orientation. -/

namespace Bounds.Signed
open RelaxedCollatz
open scoped Classical

variable {c : ℤ} {rev : Bool} {x y a b n R : ℕ}

def Done (c : ℤ) (rev : Bool) (R x n : ℕ) : Prop :=
  ∃ y a b, Valid c rev y ∧ y ≤ 2^R ∧ Route c rev x a b y ∧ a+b ≤ n

theorem Done.prepend (h : Done c rev R y n) (p : Route c rev x a b y) :
    Done c rev R x (a+b+n) := by
  obtain ⟨z,i,j,hz,hl,q,hq⟩ := h
  exact ⟨z,a+i,b+j,hz,hl,p.append q,by omega⟩

theorem Done.weaken {m : ℕ} (h : Done c rev R x n) (hm : n ≤ m) : Done c rev R x m := by
  obtain ⟨z,i,j,hz,hl,q,hq⟩ := h
  exact ⟨z,i,j,hz,hl,q,hq.trans hm⟩

namespace Blocks

theorem quadratic (prog : Blocks c rev R) (x : ℕ) (hx : Valid c rev x) :
    Done c rev R x (2*R*(Nat.log 2 x)^2) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases small : x ≤ 2^R
    · exact ⟨x,0,0,hx,small,Route.nil rev hx.pos,Nat.zero_le _⟩
    have hl : R ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) (by omega)
    obtain ⟨y,hy,hg,_,a,b,p,cost,_⟩ := prog 1 x hx (by simpa using hl)
    have hd := log_drop hy.pos hg
    have hyx : y < x := by
      by_contra! h
      have := Nat.log_mono_right (b:=2) h
      omega
    have hc : a+b ≤ 2*R*Nat.log 2 x := by
      rw [Nat.mul_one] at cost
      apply cost.trans
      rw [Nat.mul_comm 2,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    apply ((ih y hyx hy).prepend p).weaken
    have ht := Saving.telescope hd
    rw [Nat.one_mul] at ht
    exact (Nat.add_le_add_right hc _).trans
      (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ ht)

theorem exists_done (prog : Blocks c rev R) (hx : Valid c rev x) :
    ∃ n, Done c rev R x n := ⟨_,prog.quadratic x hx⟩

/-- The price function is extended by zero off the valid domain. -/
noncomputable def price (prog : Blocks c rev R) (x : ℕ) : ℕ :=
  if hx : Valid c rev x then Nat.find (prog.exists_done hx) else 0

theorem attained (prog : Blocks c rev R) (hx : Valid c rev x) :
    Done c rev R x (prog.price x) := by
  rw [price,dif_pos hx]
  exact Nat.find_spec (prog.exists_done hx)

theorem price_le (prog : Blocks c rev R) (h : Done c rev R x n) :
    prog.price x ≤ n := by
  unfold price
  split
  · exact Nat.find_min' _ h
  · exact Nat.zero_le _

theorem extend (prog : Blocks c rev R) (hy : Valid c rev y)
    (p : Route c rev x a b y) : prog.price x ≤ a+b+prog.price y :=
  prog.price_le ((prog.attained hy).prepend p)

theorem base (prog : Blocks c rev R) (x : ℕ) (_hx : 0 < x) :
    prog.price x ≤ 2*R*(Nat.log 2 x)^2 := by
  by_cases h : Valid c rev x
  · exact prog.price_le (prog.quadratic x h)
  · rw [price,dif_neg h]
    exact Nat.zero_le _

end Blocks
end Bounds.Signed
