import Bounds.LadderSample

/-!
# A quantitative obstruction to long sparse expansions

The parameter s is the saving over the direct cost per term.
The threshold m needs only be exponential in its square. The proof
uses integers and rationals, finite sums and the external project's
elementary normalized powers. No analytic input is needed.
-/

namespace Bounds
open Ladder

/-- The power-of-two exponent of a sparse expansion, measured at
the binary logarithm of its input. -/
theorem ladder {s m J K L x y a b : ℕ} (hs : 1000000 ≤ s)
    (hm : 2^(4*s^2) ≤ m) (hL : m ≤ L)
    (hJ : J ≤ 2^(L / s)) (hK : K ≤ 2^(L / s))
    (hx : 2^L ≤ x) (hx' : x ≤ 2^(L+1))
    (h : SparseEq J K L x y a b) :
    s*b ≤ 100000*(m+J+1)*L := by
  obtain ⟨t,v,h₀,r,hv,hh,h₁,hr,hu,hr',hl,ho⟩ := grid_step (by omega : 3 ≤ s) hm
  have hs0 : 0 < s := by omega
  have h₂ : h₀ ≤ L/s := (Nat.le_div_iff_mul_le hs0).mpr (hh.trans hL)
  let n := Ladder.span L h₀
  have hsL := (Nat.le_self_pow (by decide : 2 ≠ 0) s).trans
    (h₁.trans (h₂.trans (Nat.div_le_self _ _)))
  obtain ⟨hR,hR'⟩ := scale_coarse hs hsL
  obtain ⟨hsn,_,_,hn⟩ := span_estimate (n:=n) hs h₁ h₂ rfl
  have hn' : n ≤ 64*(L/s) := (Nat.le_mul_of_pos_left _ hs0).trans hn
  have hnL : n ≤ L := by omega
  let G := gap L s
  have hG : s*G ≤ 10000*L := by
    unfold G gap
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le L s)
  by_contra! hb
  have hb' : 2*(J*(2*G+1))+v*n+G ≤ b := by
    apply le_of_mul_le_mul_left _ hs0
    refine le_trans ?_ hb.le
    calc
      _ = (2*J)*(2*(s*G)+s) + (v*s)*n + s*G := by ring
      _ ≤ (2*J)*(2*(10000*L)+L) + m*L + 10000*L := by gcongr
      _ = 40002*(J*L) + m*L + 10000*L := by ring
      _ ≤ 100000*(J*L) + 100000*(m*L) + 100000*L := by omega
      _ = _ := by ring
  obtain ⟨V,hV,hd,T,hT,hT',hg⟩ :=
    sampled (W:=tolerance L s) (n:=n) h hJ hK hx hx'
      (by omega) (by omega) (by omega) (by unfold G gap;omega)
      (by unfold tolerance;omega) hr hu ho hb'
  exact no_grid hs h₁ h₂ rfl hV hd hr hr' hl hT hT' hg

end Bounds
