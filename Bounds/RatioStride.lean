import Bounds.RatioChain

/-! An effective choice of the sampling stride. -/
namespace Bounds.Ratio

def index (v : ℕ) : ℕ := Nat.log 3 (2^v) + 1

def stepRatio (v : ℕ) : ℚ := 3^(index v) / 2^v

theorem stepRatio_bounds (v : ℕ) : 1 ≤ stepRatio v ∧ stepRatio v ≤ 3 := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^v)
  have h' := Nat.pow_log_le_self 3 (by positivity : (2:ℕ)^v ≠ 0)
  rw [stepRatio, index, one_le_div (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · exact_mod_cast h.le
  · rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h') (by norm_num)

theorem stepRatio_next (v : ℕ) :
    ∃ a : ℤ, (a = 1 ∨ a = 3) ∧ stepRatio (v+1) = a * (stepRatio v/2) := by
  have hc : Nat.log 3 (2^(v+1)) ≤ Nat.log 3 (2^v) + 1 := by
    apply Nat.le_of_lt_succ
    apply Nat.log_lt_of_lt_pow (by positivity)
    rw [pow_succ, pow_succ]
    exact Nat.mul_lt_mul_of_lt_of_le
      (Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^v)) (by decide) (by decide)
  have hd : Nat.log 3 (2^v) ≤ Nat.log 3 (2^(v+1)) :=
    Nat.log_mono_right (Nat.pow_le_pow_right (by decide) (by omega))
  have h : index (v+1) = index v ∨ index (v+1) = index v + 1 := by
    unfold index
    omega
  rcases h with h|h
  · refine ⟨1,Or.inl rfl,?_⟩
    simp [stepRatio, h, pow_succ]
    field_simp
  · refine ⟨3,Or.inr rfl,?_⟩
    simp [stepRatio, h, pow_succ]
    field_simp

/-- Every sufficiently long window of possible strides contains a ratio
where all nonconstant irreducibles in the given height box are separated
from zero. -/
theorem stride {H d E k : ℕ} (v₀ : ℕ)
    (hE : (4*d+(H+2*d))*(2*d) < E) (hk : 2*H < k) :
    ∃ v t : ℕ, v₀ ≤ v ∧ v ≤ v₀+k ∧ 1 ≤ (3:ℚ)^t / 2^v ∧ (3:ℚ)^t / 2^v ≤ 3 ∧
      ¬ ∃ p, Tiny H d E ((3:ℚ)^t / 2^v) p := by
  obtain ⟨i,hi,h⟩ := avoid (r:=fun j => stepRatio (v₀+j))
    (fun _ => stepRatio_bounds _) (fun j => by
      simp only [← Nat.add_assoc]
      exact stepRatio_next _) hE hk
  exact ⟨v₀+i,index (v₀+i),Nat.le_add_right ..,Nat.add_le_add_left hi _,
    (stepRatio_bounds _).1, (stepRatio_bounds _).2,h⟩

end Bounds.Ratio
