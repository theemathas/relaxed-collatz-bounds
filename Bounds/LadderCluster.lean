import Bounds.LadderClusterApprox
import Bounds.LadderClusterCancel
import Bounds.LadderClusterStride

/-! A high power with small value and prescribed coefficient holes. -/

namespace Bounds.Ratio
open Polynomial

theorem cluster {k d m G H h : ℕ} {r : ℚ} (S : Finset ℕ)
    (hr : 1 ≤ r) (hr' : r ≤ 3) (hA : h+3*d+3 ≤ H*d)
    (hk : k*(H+d) ≤ G) (hm : m+10 ≤ G) (hs : 4*S.card ≤ m) :
    ∃ A B : ℤ[X], A ≠ 0 ∧ B ≠ 0 ∧ A.natDegree ≤ d ∧ B.natDegree ≤ m ∧
      Small A H ∧ Small B G ∧ |eval r (rat A)| * 2^h ≤ 1 ∧
      (A^k*B).natDegree ≤ k*d+m ∧ Small (A^k*B) (3*G) ∧
      ∀ i ∈ S, (A^k*B).coeff i = 0 := by
  obtain ⟨A,hA,hd,ha,hv⟩ := cluster_approx hr hr' hA
  obtain ⟨B,hB,hd',hb,hp,hz⟩ := cluster_cancel S ((ha.power hd k).weaken hk) hm hs
  exact ⟨A,B,hA,hB,hd,hd',ha,hb,hv,natDegree_mul_le.trans
    (Nat.add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hd)) hd'),hp,hz⟩

#print axioms cluster

end Bounds.Ratio
