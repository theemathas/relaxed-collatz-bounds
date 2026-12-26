import Bounds.LadderRatioWeightedSample
import Bounds.LadderRatioStride

/-!
# A separated full window of linear length

At precision G bits and scale at most GD bits, a window of length
30,000,000 D suffices. This uses an adaptive choice of the two
pigeonhole relations, keeping a single algebraic exclusion test.
-/

namespace Bounds.Ratio

variable {L G D T e R A Q : ℕ}

private theorem exponent_scale (hN : 30000000*D ≤ L)
    (hT' : T ≤ 2^(2*L)) :
    ∃ A : ℕ, 30000000*D ≤ A ∧ A ≤ L ∧ T ≤ 2^(2*A) ∧ A ≤ Nat.log 2 T + 1 + 30000000*D := by
  let A := max (30000000*D) (min L (Nat.log 2 T+1))
  refine ⟨A,le_max_left ..,by unfold A; omega,?_,by unfold A; omega⟩
  by_cases h : L ≤ A
  · exact hT'.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) T).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold A at *; omega))

private theorem exponent_degree (hD : 10^10 ≤ D)
    (he : 10^8*D ≤ e) (hG : G < (e+1)*10^8)
    (hA : A ≤ G*D) :
    ∃ R Q : ℕ, R ≤ 5000*D ∧ Q ≤ 120*e ∧
      10*A ≤ 250000*e*R ∧ 10*A ≤ Q*(10000000*D) ∧
      250000*e*R ≤ 10*A+250000*e ∧ Q*(10000000*D) ≤ 10*A+10000000*D := by
  have ceiling (a b : ℕ) (hb : 0 < b) :
      ∃ u : ℕ, a ≤ b*u ∧ b*u ≤ a+b := by
    have := Nat.mod_add_div a b
    have := Nat.mod_lt a hb
    refine ⟨a/b+1,?_⟩
    rw [Nat.mul_succ]
    omega
  obtain ⟨R,hR,hR'⟩ := ceiling (10*A) (250000*e) (by omega)
  obtain ⟨Q,hQ,hQ'⟩ := ceiling (10*A) (10000000*D) (by omega)
  rw [mul_comm _ Q] at hQ hQ'
  refine ⟨R,Q,?_,?_,hR,hQ,hR',hQ'⟩
  · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 250000*e)
    have h₁ : 1000*e ≤ e*D := by
      rw [mul_comm 1000]
      exact Nat.mul_le_mul_left _ (by omega)
    have h₂ : 1000*D ≤ e*D := Nat.mul_le_mul_right _ (by omega)
    linarith only [Nat.mul_le_mul_right D hG.le, h₁, h₂, hR', hA, Nat.zero_le (e*D)]
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 10000000*D)
    have h₁ : 1000*D ≤ e*D := Nat.mul_le_mul_right _ (by omega)
    linarith only [Nat.mul_le_mul_right D hG.le, h₁, hQ', hA, Nat.zero_le (e*D)]

private theorem exponent_cost (hD : 10^10 ≤ D)
    (he : 10^8*D*(Nat.log 2 D+1) ≤ e) (hG : 10^8*e ≤ G)
    (hA : A ≤ Nat.log 2 T + 1 + 30000000*D) (hq : Q ≤ 120*e)
    (hR : 250000*e*R ≤ 10*A+250000*e)
    (hQ : Q*(10000000*D) ≤ 10*A+10000000*D) :
    20*(500*e+2*(5000*D))*R+20*(5000*D)*(Nat.log 2 D+26+Q)+
      (2*(10000000*D)+Q+30000000*D) < G/100+Nat.log 2 T := by
  have hd : 10^8*D ≤ e := (Nat.le_mul_of_pos_right _ (by omega)).trans he
  have hx : 20*(500*e+2*(5000*D))*R ≤ 12000*e*R :=
    Nat.mul_le_mul_right _ (by omega)
  have hg : 1000000*e ≤ G/100 := by omega
  have hu : 20*(5000*D)*(Nat.log 2 D+26) ≤ e := by
    linarith only [he, Nat.zero_le D, Nat.zero_le (D*Nat.log 2 D)]
  linarith only [hd,hx,hg,hu,hD,hA,hq,hR,hQ,Nat.zero_le (Nat.log 2 T)]

private theorem unit_lower (hG : 10^16*D*(Nat.log 2 D + 1) ≤ G) :
    10^8*D*(Nat.log 2 D+1) ≤ G/10^8 := by
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  rw [show 10^8*D*(Nat.log 2 D+1)*10^8 = 10^16*D*(Nat.log 2 D+1) by ring]
  exact hG

/-- A sampling gap in a window linear in D, uniformly in the multiplier. -/
theorem short_gap (hD : 10^10 ≤ D) (hG : 10^16*D*(Nat.log 2 D + 1) ≤ G)
    (hL : G ≤ L) (hL' : L ≤ G*D) :
    ∃ v t : ℕ, 1000*G ≤ v ∧ v ≤ 2000*G ∧
      1 ≤ (3:ℚ)^t / 2^v ∧ (3:ℚ)^t / 2^v ≤ 3 ∧
      ∀ T : ℕ, 1 ≤ T → T ≤ 2^(2*L) → ∃ i : Fin (30000000*D),
        ∀ y : ℤ, 1 < 2^(G/100) * |T * ((3:ℚ)^t / 2^v)^i.val - (y:ℚ)| := by
  let e := G/10^8
  have h₀ := unit_lower hG
  have he : 10^8*D ≤ e :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos (Nat.log 2 D))).trans h₀
  have hg : 10^8*e ≤ G := by unfold e; omega
  have hg' : G < (e+1)*10^8 := by unfold e; omega
  obtain ⟨v,t,hv,hv',hr,hr',h⟩ := Weighted.stride (1000*G)
    (show 5000*D ≤ 500*e by omega) (show 2*(500*e) < 1000*G by omega)
  refine ⟨v,t,hv,by omega,hr,hr',?_⟩
  intro T hT hT'
  by_contra! hW
  obtain ⟨A,hN,hA,hT₂,hA'⟩ := exponent_scale (D:=D) (by omega) hT'
  obtain ⟨R,Q,hr₀,hq₀,hP,hQ,hR',hQ'⟩ :=
    exponent_degree hD he hg' (hA.trans hL')
  have hu₀ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) D
  have hu : 10000000*D+1 ≤ 2^(Nat.log 2 D+26) := by
    rw [show Nat.log 2 D+26=Nat.log 2 D+1+25 by omega,pow_add]
    omega
  have hu' : Nat.log 2 D ≤ D := Nat.log_le_self _ _
  have hc := exponent_cost hD h₀ hg hA' hq₀ hR' hQ'
  exact h (Weighted.extract hr hr' hT hT₂ (by omega) (by omega) hN hP hQ (by omega)
    (by omega) hu hr₀ (by omega) (Nat.pow_log_le_self 2 (by omega : T ≠ 0)) hc hW)

/-- Digit sums separated at scale L using only 30,000,000 D positions. -/
theorem short_spread (hD : 10^10 ≤ D) (hG : 10^16*D*(Nat.log 2 D + 1) ≤ G)
    (hL : G ≤ L) (hL' : L ≤ G*D) :
    ∃ v t : ℕ, 1000*G ≤ v ∧ v ≤ 2000*G ∧
      1 ≤ (3:ℚ)^t / 2^v ∧ (3:ℚ)^t / 2^v ≤ 3 ∧
      ∃ a : Fin (2^L) → Fin (30000000*D) → ℤ, (∀ u i, (a u i).natAbs ≤ 2^G) ∧
        ∀ u w, u ≠ w → 1 ≤ 2^L * |∑ i, ((a u i:ℚ)-a w i)*((3:ℚ)^t / 2^v)^i.val| := by
  obtain ⟨v,t,hv,hv',hr,hr',hgap⟩ := short_gap hD hG hL hL'
  have hGD : 10^16*D ≤ G :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos (Nat.log 2 D))).trans hG
  have hm := spread_size_linear (N:=30000000*D) hD (by omega) hL' (by omega)
  obtain ⟨a,ha,hs⟩ := spread (by omega) (by omega) hL hm hgap
  refine ⟨v,t,hv,hv',hr,hr',a,fun u i => ?_,hs⟩
  exact (ha u i).trans (Nat.pow_le_pow_right (by decide) (by omega))

end Bounds.Ratio
