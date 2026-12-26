import Bounds.BasinTubeBand

/-! The cost of prescribing a profile is at least that of prescribing
its average slope. Compare the whole sum to a single arbitrary tilt. -/
noncomputable section
namespace Bounds.BasinMean
open Density Finset

theorem profile_sum (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ μ) (m : ℕ) :
    0 ≤ (∑ k ∈ range m, p k) ∧ (∑ k ∈ range m, p k) ≤ m ∧
      (∑ k ∈ range m, envelope (p k)) ≤ 0 := by
  refine ⟨sum_nonneg (fun k _ => (hp k).1),?_,
    sum_nonpos (fun k _ => envelope_nonpos (hp k).1)⟩
  apply le_trans (b:=∑ _k ∈ range m, (1:ℝ))
  · exact sum_le_sum fun k _ => (hp k).2.trans (μ_half.trans (by norm_num))
  simp

theorem profile_avg (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ μ) {m : ℕ} (hm : 0 < m) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ μ ∧ (∑ k ∈ range m, p k) = q*m ∧
      (∑ k ∈ range m, envelope (p k)) ≤ m*envelope q := by
  let q := (∑ k ∈ range m, p k)/(m:ℝ)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have he : (∑ k ∈ range m, p k) = q*m := (div_mul_cancel₀ _ hm'.ne').symm
  refine ⟨q,div_nonneg (profile_sum p hp m).1 hm'.le,?_,he,?_⟩
  · apply (div_le_iff₀ hm').mpr
    apply le_trans (b:=∑ _k ∈ range m, μ) (sum_le_sum fun k _ => (hp k).2)
    simp [mul_comm]
  rw [←div_le_iff₀' hm']
  letI : Nonempty (Set.Ici (0:ℝ)) := ⟨⟨0,show (0:ℝ) ≤ 0 from le_rfl⟩⟩
  apply le_ciInf
  intro θ
  apply (div_le_iff₀ hm').mpr
  apply le_trans (b:=∑ k ∈ range m, (pressure θ + θ.val*p k))
    (sum_le_sum fun k _ => envelope_le (hp k).1 θ.property)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum,he]
  exact le_of_eq (by ring)

#print axioms profile_avg
#print axioms profile_sum
end Bounds.BasinMean
