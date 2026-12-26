import Bounds.LadderRatioSample
import Bounds.LadderSpread
import Bounds.RatioStride
import Mathlib.Data.Nat.Cast.Order.Ring

/-!
# A sampling stride with a separated full window

A polynomial window length suffices. At some common stride, no
small positive integral denominator approximates the entire window
at once. Fourier smoothing then gives the separated digit sums
used in entropy compression.
-/

namespace Bounds.Ratio

private theorem stride_params {D G L : ℕ}
    (hD : 10^10 ≤ D) (hG : D^20 ≤ G) (hL : G ≤ L) (hL' : L ≤ G*D) :
    ∃ K d P Q E : ℕ, 2*K+2 ≤ D^10 ∧ d ≤ K ∧ D^10 ≤ L ∧
      10*L ≤ P*d ∧ 10*L ≤ Q*K ∧ Q ≤ P ∧
      P + 10*D^10 + E*d + 10 ≤ G/100 ∧
      (4*d+((2*K+Q)+2*d))*(2*d) < E ∧ 2*(2*K+Q) < 1000*G := by
  let e := G / D^10
  have hd : 0 < D := by omega
  have he : D^10 ≤ e := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    simpa only [← pow_add] using (show D^20 ≤ G from hG)
  have he' : 1 ≤ e := (Nat.one_le_pow _ _ hd).trans he
  have hbig : e * D^10 ≤ G := Nat.div_mul_le_self ..
  have hthin : G ≤ 2 * (e * D^10) := by
    have := Nat.mod_add_div G (D^10)
    rw [mul_comm (D^10)] at this
    have := Nat.mod_lt G (show 0 < D^10 by positivity)
    have : D^10 ≤ e * D^10 := Nat.le_mul_of_pos_left _ he'
    unfold e at *
    omega
  have hD' (i j : ℕ) (h : i ≤ j) : D^i ≤ D^j := Nat.pow_le_pow_right hd h
  have hm (i j : ℕ) (h : i ≤ j) : e*D^i ≤ e*D^j := Nat.mul_le_mul_left _ (hD' i j h)
  have hsmall : D^10 ≤ e * D^9 := he.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hbudget : 1000000 * (e * D^9) ≤ G := by
    refine le_trans ?_ hbig
    calc
      _ ≤ D * (e * D^9) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hprod : 10*L ≤ 100 * e * D^11 := by
    have := hL'.trans (Nat.mul_le_mul_right D hthin)
    rw [show D^11 = D^10 * D by ring]
    linarith
  refine ⟨D^6,D^2,100*e*D^9,100*e*D^5,1000*e*D^7,?_,hD' _ _ (by decide),
    (he.trans (Nat.le_mul_of_pos_right _ (by positivity))).trans (hbig.trans hL),?_,?_,?_,?_,?_,?_⟩
  · have : 4*D^6 ≤ D^10 := by
      refine le_trans ?_ (hD' 7 10 (by decide))
      rw [show D^7 = D * D^6 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have : 1 ≤ D^6 := Nat.one_le_pow _ _ hd
    omega
  · simpa only [mul_assoc, ← pow_add] using hprod
  · simpa only [mul_assoc, ← pow_add] using hprod
  · exact Nat.mul_le_mul_left _ (hD' _ _ (by decide))
  · apply (Nat.le_div_iff_mul_le (by decide)).mpr
    linarith [show 0 < e*D^9 by positivity]
  · have h₂ := hD' 2 6 (by decide)
    have h₆ : D^6 ≤ e*D^5 :=
      (hD' _ _ (by decide)).trans (he.trans (Nat.le_mul_of_pos_right _ (by positivity)))
    have h₇ : 0 < e*D^7 := by positivity
    linarith [Nat.mul_le_mul_right (D^2) h₂, Nat.mul_le_mul_right (D^2) h₆]
  · linarith [hD' 6 10 (by decide), hm 5 9 (by decide), (show 0 < e*D^10 by positivity).trans_le hbig]

/-- This stride rules out simultaneous exponentially precise approximations
with a common bounded denominator over the complete window. -/
theorem stride_gap {D G L : ℕ}
    (hD : 10^10 ≤ D) (hG : D^20 ≤ G) (hL : G ≤ L) (hL' : L ≤ G*D) :
    ∃ v t : ℕ, 1000*G ≤ v ∧ v ≤ 2000*G ∧
      1 ≤ (3:ℚ)^t / 2^v ∧ (3:ℚ)^t / 2^v ≤ 3 ∧
      ∀ T : ℕ, 1 ≤ T → T ≤ 2^(2*L) → ∃ i : Fin (D^10),
        ∀ y : ℤ, 1 < 2^(G/100) * |T * ((3:ℚ)^t / 2^v)^i.val - (y:ℚ)| := by
  obtain ⟨K,d,P,Q,E,hK,hd,hN,hP,hQ,hQ',hE,hE',hk⟩ := stride_params hD hG hL hL'
  obtain ⟨v,t,hv,hv',hr,hr',h⟩ := stride (1000*G) hE' hk
  refine ⟨v,t,hv,by omega,hr,hr',?_⟩
  intro T hT hT'
  by_contra! hW
  obtain ⟨p,hp,hp₁,hp₂,hp₃,hp₄⟩ := extract hr hr' hT hT' hK hd hN hP hQ hQ' hE hW
  exact h ⟨p,hp,hp₁,hp₂,hp₃,hp₄⟩

theorem spread_size_linear {G L N D : ℕ}
    (hD : 10^10 ≤ D) (hGD : 10^10*D ≤ G) (hL : L ≤ G*D) (hN : N ≤ G*D) :
    1000*(L+N+1) ≤ 2^(G/1000) := by
  let k := G/2000
  have ha : G ≤ 2100*k := by unfold k; omega
  have hb : 4000000*D ≤ k := by unfold k; omega
  have hc : 0 < G*D := mul_pos (by omega) (by omega)
  refine le_trans ?_ (Nat.pow_le_pow_right (n:=2) (by decide)
    (show 2*k ≤ G/1000 by unfold k; omega))
  refine le_trans ?_ (Nat.two_mul_sq_add_one_le_two_pow_two_mul k)
  linarith [Nat.mul_le_mul ha hb]

theorem spread_size {G L N D : ℕ}
    (hD : 10^10 ≤ D) (hG : D^2 ≤ G) (hL : L ≤ G*D) (hN : N ≤ G*D) :
    1000*(L+N+1) ≤ 2^(G/1000) := by
  have hGD : 10^10 * D ≤ G := by
    rw [sq] at hG
    exact (Nat.mul_le_mul_right _ hD).trans hG
  exact spread_size_linear hD hGD hL hN

/-- Separated digit sums, in the shape used by entropy compression. -/
theorem stride_spread {D G L : ℕ}
    (hD : 10^10 ≤ D) (hG : D^20 ≤ G) (hL : G ≤ L) (hL' : L ≤ G*D) :
    ∃ v t : ℕ, 1000*G ≤ v ∧ v ≤ 2000*G ∧
      1 ≤ (3:ℚ)^t / 2^v ∧ (3:ℚ)^t / 2^v ≤ 3 ∧
      ∃ a : Fin (2^L) → Fin (D^10) → ℤ, (∀ u i, (a u i).natAbs ≤ 2^G) ∧
        ∀ u w, u ≠ w → 1 ≤ 2^L * |∑ i, ((a u i:ℚ)-a w i)*((3:ℚ)^t / 2^v)^i.val| := by
  obtain ⟨v,t,hv,hv',hr,hr',hgap⟩ := stride_gap hD hG hL hL'
  have hd : 0 < D := by omega
  have h₂ : D^2 ≤ G := (Nat.pow_le_pow_right hd (by decide : 2 ≤ 20)).trans hG
  have h₁ : D ≤ G := (by simpa using Nat.pow_le_pow_right hd (by decide : 1 ≤ 2) : D ≤ D^2).trans h₂
  have hN := ((Nat.pow_le_pow_right hd (by decide : 10 ≤ 20)).trans hG).trans (hL.trans hL')
  have hm := spread_size hD h₂ hL' hN
  obtain ⟨a,ha,hs⟩ := spread (by positivity) (by omega) hL hm hgap
  refine ⟨v,t,hv,hv',hr,hr',a,fun u i => ?_,hs⟩
  exact (ha u i).trans (Nat.pow_le_pow_right (by decide) (by omega))

end Bounds.Ratio
