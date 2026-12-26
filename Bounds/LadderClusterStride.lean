import Bounds.LadderRatioWeightedFactor

/-!
# One stride for every short polynomial

In the absence of a weighted hit every nonzero integer polynomial
has normalized score at least one, without an irreducibility
assumption. The weighted score only costs the product of the degree
and the logarithmic height allowance plus a quadratic in the degree.
-/

namespace Bounds.Ratio
open Polynomial

theorem cluster_stride_sharp {G H d : ℕ} (hG : H+d+1 ≤ G) :
    ∃ v t : ℕ, 1000*G ≤ v ∧ v ≤ 2000*G ∧
      1 ≤ (3:ℚ)^t / 2^v ∧ (3:ℚ)^t / 2^v ≤ 3 ∧
      ∀ A : ℤ[X], A ≠ 0 → A.natDegree ≤ d → Small A H →
        1 ≤ |eval ((3:ℚ)^t / 2^v) (rat A)| * 2^(100*d*(H+d+1)) := by
  let M := d+1+H
  let F := d+M
  obtain ⟨v,t,hv,hv',hr,hr',hmiss⟩ :=
    Weighted.stride (d:=d) (F:=F) (k:=1000*G) (1000*G)
      (by unfold F; omega) (by unfold F M; omega)
  refine ⟨v,t,hv,by omega,hr,hr',?_⟩
  intro A ha hd hA
  let r := (3:ℚ)^t/2^v
  have hm : Weighted.mass A ≤ 2^M := measure (Nat.lt_succ_of_le hd) hA
  have hscore : 1 ≤ Weighted.score F d r A :=
    le_of_not_gt fun h => hmiss (Weighted.hit ha h hd hm le_rfl)
  have he : 20*(F+2*d)*d+20*d*M ≤ 100*d*(H+d+1) := by
    unfold F M
    nlinarith
  have hs : Weighted.score F d r A ≤
      (↑(|eval r (rat A)| * (2:ℚ)^(100*d*(H+d+1))):ℝ) := by
    unfold Weighted.score
    push_cast
    rw [mul_comm |(↑(eval r (rat A)):ℝ)|]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    refine (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.mul_le_mul_left (20*(F+2*d)) hd))
        (pow_le_pow_left₀ (mahlerMeasure_nonneg _) hm (20*d))
        (pow_nonneg (mahlerMeasure_nonneg _) _) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_add, Nat.mul_comm M]
    exact pow_le_pow_right₀ (by norm_num) he
  change 1 ≤ |eval r (rat A)| * 2^(100*d*(H+d+1))
  exact_mod_cast hscore.trans hs

theorem cluster_stride {G H d : ℕ} (hG : H+d+1 ≤ G) :
    ∃ v t : ℕ, 1000*G ≤ v ∧ v ≤ 2000*G ∧
      1 ≤ (3:ℚ)^t / 2^v ∧ (3:ℚ)^t / 2^v ≤ 3 ∧
      ∀ A : ℤ[X], A ≠ 0 → A.natDegree ≤ d → Small A H →
        1 ≤ |eval ((3:ℚ)^t / 2^v) (rat A)| * 2^(1000*d*(H+d+1)) := by
  obtain ⟨v,t,hv,hv',hr,hr',h⟩ := cluster_stride_sharp hG
  refine ⟨v,t,hv,hv',hr,hr',fun A ha hd hA => (h A ha hd hA).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 100 ≤ 1000)))) (abs_nonneg _)

#print axioms cluster_stride

end Bounds.Ratio
