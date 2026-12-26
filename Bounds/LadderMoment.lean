import Bounds.LadderMomentGrid
import Bounds.LadderSample

/-!
# Quantitative sparse arithmetic via many exact moments

The bit-length threshold for a saving s can be taken exponential in
s log s. Only the number of exponents, their normalized sizes and
the one sparse equation are used.
-/

namespace Bounds
open Ladder

/-- The stronger sparse arithmetic estimate, in the parameter range
used for quantitative descent. -/
theorem ladderMoment {s m J K L x y a b : ℕ} (hs : 1000000 ≤ s)
    (hm : 2^(4*(s*(Nat.log 2 s + 1))) ≤ m)
    (hL : m^100 ≤ L) (hmax : L ≤ 2^(s^2))
    (hJ : J ≤ m^2) (hK : K ≤ 2^(L/s))
    (hx : 2^L ≤ x) (hx' : x ≤ 2^(L+1))
    (h : SparseEq J K L x y a b) :
    s*b ≤ 100000*(m+J+1)*L := by
  have hlog : s ≤ s*(Nat.log 2 s + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hsm : s ≤ m :=
    ((by omega : s ≤ 4*(s*(Nat.log 2 s + 1))).trans Nat.lt_two_pow_self.le).trans hm
  have hs0 : 0 < s := by omega
  have hm0 : 0 < m := by omega
  have hmL : m ≤ L := (Nat.le_self_pow (by decide : 100 ≠ 0) _).trans hL
  have hJ' : J ≤ 2^(L/s) := by
    apply le_trans _ Nat.lt_two_pow_self.le
    apply (Nat.le_div_iff_mul_le hs0).mpr
    refine (Nat.mul_le_mul hJ hsm).trans ?_
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right hm0 (by decide : 2+1 ≤ 100)).trans hL
  obtain ⟨t,v,h₀,r,hv,hh,h₁,hr,hu,hr',hl,ho⟩ :=
    grid_step_of_degree (by omega : 3 ≤ s) hlog hm
  have h₂ : h₀ ≤ L/s := (Nat.le_div_iff_mul_le hs0).mpr (hh.trans hmL)
  let n := Ladder.span L h₀
  have hsL := hsm.trans hmL
  obtain ⟨hR,hR'⟩ := scale_coarse hs hsL
  obtain ⟨hsn,hn₁,_,hn⟩ := span_estimate_of_log (n:=n) hs h₁ h₂ rfl
  have hn' : n ≤ 64*(L/s) := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hn
  have hnL : n ≤ L := by omega
  have hmn : m^99 ≤ n := by
    apply le_of_mul_le_mul_left _ hm0
    rw [← pow_succ']
    have hm' := (Nat.le_mul_of_pos_right h₀ hs0).trans hh
    exact hL.trans ((show L ≤ h₀*n by omega).trans (Nat.mul_le_mul_right n hm'))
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
  obtain ⟨V,hV,hd,hend,T,hT,hT',hg⟩ :=
    sampled_with_runs (W:=tolerance L s) (n:=n) h hJ' hK hx hx'
      (by omega) (by omega) (by omega) (by unfold G gap;omega)
      (by unfold tolerance;omega) hr hu ho hb'
  have hsize : ((ends V).card + 1)^2 * s^24 ≤ n := by
    have he : (ends V).card + 1 ≤ m^3 := by
      have h₃ : 2 ≤ m^2 := (by omega : 2 ≤ m).trans (Nat.le_self_pow (by decide) _)
      have h₄ : m^2 * 2 ≤ m^3 := by
        rw [show m^3=m^2*m by ring]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left he 2) (Nat.pow_le_pow_left hsm 24)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact (Nat.pow_le_pow_right hm0 (by decide : 3*2+24 ≤ 99)).trans hmn
  exact no_moment_grid hs h₁ h₂ rfl (hnL.trans hmax) hsize hV hd hr hr' hl hT hT' hg

end Bounds
