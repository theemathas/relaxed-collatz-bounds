import Bounds.LogTransfer

/-! The single log saving extends first to signed orbit problems with
c prime to 6, then through the arbitrary signed reduction. -/

namespace Bounds.LogSaving
open RelaxedCollatz Signed

private theorem signed (arith : Input) {c : ℤ} (hc : c.natAbs.Coprime 6) :
    ∃ C, ∀ L x y : ℕ, 0 < x → 0 < 2*(x:ℤ)+c → y%3 ≠ 0 →
      Nat.log 2 x ≤ L → Nat.log 2 y ≤ L →
      (Orbit c x y ↔ ∃ a b, Counted c x a b y ∧
        Nat.log 2 L*(a+b) ≤ C * L^2) := by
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
  have mid : Nat.log 2 L*(r+s) ≤ M*L^2 := by
    rw [mul_comm (Nat.log 2 L)]
    exact Nat.mul_le_mul hr
      ((Nat.log_le_self 2 L).trans (Nat.le_self_pow (by decide) L))
  refine ⟨_,_,p.append (g.append q),?_⟩
  rw [show a+(r+i)+(b+(s+j)) = (a+b)+(r+s)+(i+j) by omega]
  simpa only [Nat.mul_add,Nat.add_mul] using Nat.add_le_add (Nat.add_le_add cost₁ mid) cost₂

def shape : Shape 1 (fun L => L^2) where
  A := 2
  B := 4
  linear := by
    intro L
    rw [pow_one]
    by_cases h : L=0
    · simp [h]
    calc
      _ ≤ L*(2*L) := Nat.mul_le_mul (Nat.log_le_self ..) (by omega)
      _ = 2*L^2 := by ring
  grow := by
    intro L hL
    calc
      _ ≤ (2*L)^2 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring

theorem all (a : Input) (c : ℤ) :
    ∃ C : ℕ, ∀ L x y : ℕ, Nat.log 2 x ≤ L → Nat.log 2 y ≤ L →
      (Path c x y ↔ ∃ i j, Counted c x i j y ∧ Nat.log 2 L * (i+j) ≤ C * L^2) := by
  have base : ∀ {d : ℤ}, d.natAbs.Coprime 6 →
      ∃ C, Basic 1 (fun L => L^2) d C := by
    intro d hd
    obtain ⟨C,q⟩ := signed a hd
    refine ⟨C,?_⟩
    intro L x y hx h hy hl hu ho
    simpa only [Fast,pow_one] using (q L x y hx h hy hl hu).mp ho
  simpa only [AllPairs,pow_one] using shape.transfer base c

theorem pairs (a : Input) :
    ∃ C : ℕ, ∀ L x y, 0 < x → y%3 ≠ 0 → Nat.log 2 x ≤ L → Nat.log 2 y ≤ L →
      ∃ i j, Runs x i j y ∧ Nat.log 2 L*(i+j) ≤ C * L^2 := by
  obtain ⟨C,h⟩ := signed a (c:=1) (by decide)
  refine ⟨C,?_⟩
  intro L x y hx hy hl hu
  have ho : Orbit 1 x y := ⟨0,0,one_dvd _⟩
  obtain ⟨i,j,p,hp⟩ := (h L x y hx (by omega) hy hl hu).mp ho
  exact ⟨i,j,by simpa using Moment.convert_one p,hp⟩

theorem cost (a : Input) :
    ∃ C : ℕ, ∀ x, 0 < x →
      Nat.log 2 (Nat.log 2 x)*tau x ≤ C * (Nat.log 2 x)^2 := by
  obtain ⟨C,h⟩ := pairs a
  refine ⟨C,?_⟩
  intro x hx
  obtain ⟨i,j,p,hp⟩ := h _ x 1 hx (by decide) le_rfl (by simp)
  exact (Nat.mul_le_mul_left _ (tau_le hx (runs_steps p hx))).trans hp

end Bounds.LogSaving
