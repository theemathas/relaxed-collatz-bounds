import Bounds.MomentTransfer

/-! Signed and ordinary all-pairs consequences of the localized
arithmetic estimate. -/

namespace Bounds.Moment
open Signed RelaxedCollatz

theorem signed (arith : Arithmetic) {c : ℤ} (hc : c.natAbs.Coprime 6) :
    ∃ C, ∀ L x y : ℕ, 0 < x → 0 < 2*(x:ℤ)+c → y%3 ≠ 0 →
      Nat.log 2 x ≤ L → Nat.log 2 y ≤ L →
      (Orbit c x y ↔ ∃ a b, Counted c x a b y ∧
        Nat.log 2 L*(a+b) ≤ C * overhead L * L^2) := by
  obtain ⟨P,hP,fp⟩ := forward hc
  obtain ⟨Q,hQ,bp⟩ := backward hc
  obtain ⟨A,hA⟩ := transfer arith fp.blocks (by positivity)
  obtain ⟨B,hB⟩ := transfer arith bp.blocks (by positivity)
  obtain ⟨M,hM⟩ := bridge hc (2^(4000*P)+2^(4000*Q))
  refine ⟨A+M+B,?_⟩
  intro L x y hx hx' hy hl hu
  refine ⟨?_,fun ⟨_,_,p,_⟩ => p.path.orbit⟩
  intro ho
  obtain ⟨u,a,b,good,hU,p,cost₁⟩ := hA L x ⟨hx,hx'⟩ hl
  obtain ⟨v,i,j,unit,hV,q,cost₂⟩ := hB L y hy hu
  change Counted c x a b u at p
  change Counted c v i j y at q
  have orbit : Orbit c u v := ((p.path.orbit.symm hc).trans ho).trans (q.path.orbit.symm hc)
  obtain ⟨su,su'⟩ := (show 0 < u ∧ 0 < 2*(u:ℤ)+c from good)
  obtain ⟨r,s,g,hr⟩ := hM u (by omega) v (by omega) su su' unit orbit
  have mid : Nat.log 2 L*(r+s) ≤ M*overhead L*L^2 := by
    rw [mul_comm (Nat.log 2 L)]
    exact Nat.mul_le_mul (hr.trans (Nat.le_mul_of_pos_right _ (by unfold overhead;omega)))
      ((Nat.log_le_self 2 L).trans (Nat.le_self_pow (by decide) L))
  refine ⟨_,_,p.append (g.append q),?_⟩
  rw [show a+(r+i)+(b+(s+j)) = (a+b)+(r+s)+(i+j) by omega]
  simpa only [Nat.mul_add,Nat.add_mul] using Nat.add_le_add (Nat.add_le_add cost₁ mid) cost₂

theorem convert_one {x y : ℤ} {a b : ℕ} (p : Counted 1 x a b y) :
    Runs x.toNat a b y.toNat := by
  induction p with
  | nil => exact .nil _
  | @up x y a b hx _ ih =>
    rw [show (3*x+1).toNat = 3*x.toNat+1 by omega] at ih
    exact .up ih
  | @down x y a b p ih =>
    rw [show (2*x).toNat = 2*x.toNat by omega]
    exact .down ih

theorem pairs (arith : Arithmetic) :
    ∃ C : ℕ, ∀ L x y, 0 < x → y%3 ≠ 0 → Nat.log 2 x ≤ L → Nat.log 2 y ≤ L →
      ∃ a b, Runs x a b y ∧ Nat.log 2 L*(a+b) ≤ C * (Nat.log 2 (Nat.log 2 L)+1) * L^2 := by
  obtain ⟨C,h⟩ := signed arith (c:=1) (by decide)
  refine ⟨C,?_⟩
  intro L x y hx hy hl hu
  have ho : Orbit 1 x y := ⟨0,0,one_dvd _⟩
  obtain ⟨a,b,p,hp⟩ := (h L x y hx (by omega) hy hl hu).mp ho
  exact ⟨a,b,by simpa using convert_one p,hp⟩

theorem cost (arith : Arithmetic) :
    ∃ C : ℕ, ∀ x, 0 < x → let L := Nat.log 2 x; Nat.log 2 L*tau x ≤ C * (Nat.log 2 (Nat.log 2 L)+1) * L^2 := by
  obtain ⟨C,h⟩ := pairs arith
  refine ⟨C,?_⟩
  intro x hx
  obtain ⟨a,b,p,hp⟩ := h _ x 1 hx (by decide) le_rfl (by simp)
  exact (Nat.mul_le_mul_left _ (tau_le hx (runs_steps p hx))).trans hp

end Bounds.Moment
