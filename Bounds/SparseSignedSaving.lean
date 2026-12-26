import Bounds.SparseSignedSample

/-!
Uniform bounds for x ↦ 3x+c and exact halving, for any fixed signed c
coprime to six. The bounded bridge uses the qualitative orbit theorem.
-/

namespace Bounds.Signed

private theorem plus {L a b C D : ℕ}
    (ha : Nat.log 2 L * a^2 ≤ C*L^4) (hb : Nat.log 2 L * b^2 ≤ D*L^4) :
    Nat.log 2 L * (a+b)^2 ≤ 4*(C+D)*L^4 := by
  have h : (a+b)^2 ≤ 4*(a^2+b^2) := by
    rcases le_total a b with h|h
    · apply (Nat.pow_le_pow_left (by omega : a+b ≤ 2*b) 2).trans
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left ..)
    · apply (Nat.pow_le_pow_left (by omega : a+b ≤ 2*a) 2).trans
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  calc
    _ ≤ Nat.log 2 L * (4*(a^2+b^2)) := Nat.mul_le_mul_left _ h
    _ = 4*(Nat.log 2 L*a^2 + Nat.log 2 L*b^2) := by ring
    _ ≤ 4*(C*L^4 + D*L^4) := Nat.mul_le_mul_left 4 (Nat.add_le_add ha hb)
    _ = _ := by ring

/-- Quantitative orbit criterion. The constant may depend on c, but
works for every admissible pair of endpoints and every common upper
bound on their binary floor logarithms. -/
theorem saving {c : ℤ} (hc : c.natAbs.Coprime 6) :
    ∃ C : ℕ, ∀ L x y : ℕ, 0 < x → 0 < 2*(x:ℤ)+c → y%3 ≠ 0 →
      Nat.log 2 x ≤ L → Nat.log 2 y ≤ L →
      (Orbit c x y ↔ ∃ a b, Counted c x a b y ∧ Nat.log 2 L * (a+b)^2 ≤ C*L^4) := by
  obtain ⟨P,hP,fp⟩ := forward hc
  obtain ⟨Q,hQ,bp⟩ := backward hc
  obtain ⟨A,hA⟩ := fp.blocks.saving (by positivity)
  obtain ⟨B,hB⟩ := bp.blocks.saving (by positivity)
  obtain ⟨M,hM⟩ := bridge hc (2^(4000*P)+2^(4000*Q))
  refine ⟨4*(A+4*(M^2+B)),?_⟩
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
  have mid : Nat.log 2 L * (r+s)^2 ≤ M^2*L^4 := by
    rw [Nat.mul_comm (M^2)]
    exact Nat.mul_le_mul ((Nat.log_le_self 2 L).trans (Nat.le_self_pow (by decide) L))
      (Nat.pow_le_pow_left hr 2)
  refine ⟨_,_,p.append (g.append q),?_⟩
  rw [show a+(r+i)+(b+(s+j)) = (a+b)+((r+s)+(i+j)) by omega]
  exact plus cost₁ (plus mid cost₂)

end Bounds.Signed
