import Bounds.LadderTaoRows

/-! Absorb the polynomial costs and exponential tails. -/

noncomputable section
namespace Bounds.Tao
open Finset Filter
open scoped Topology

variable {R m A d : ℕ} {C : ℝ}

theorem q_bounded (k : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, (n:ℝ)^k*q₀^n ≤ B := by
  have h₀ := q₀_pos
  have h₁ : q₀ < 1 := by norm_num [q₀]
  have h := tendsto_pow_const_mul_const_pow_of_lt_one k h₀.le h₁
  obtain ⟨t,ht⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨(t:ℝ)^k+1,by positivity,?_⟩
  intro n
  rcases le_total t n with hn|hn
  · exact le_trans (ht n hn).le (le_add_of_nonneg_left (by positivity))
  apply le_trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ h₀.le h₁.le))
  exact (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hn) _).trans
    (le_add_of_nonneg_right zero_le_one)

theorem noise_bound (A : ℕ) (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ R : ℕ, 1 ≤ R →
      (R+1:ℝ)*noise (2*A+3) R (R^(A+2)) C ≤ D/(R:ℝ)^A := by
  obtain ⟨B,hB,h⟩ := q_bounded (A+1)
  refine ⟨8*B+12+8*C*40^(2*A+3),by positivity,?_⟩
  intro R hR
  have hx : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hp : 0 < (R:ℝ) := by positivity
  have hm : (layers R:ℝ) ≤ 3*R := by exact_mod_cast (show layers R ≤ 3*R by
    unfold layers;omega)
  have hh := one_le_pow₀ hx (n:=A+2)
  have hr := noise_nonneg (2*A+3) R (R^(A+2)) hc.le
  apply le_trans (mul_le_mul_of_nonneg_right (by linarith only [hx] :
    (R+1:ℝ) ≤ 2*R) hr)
  unfold noise
  push_cast
  rw [le_div_iff₀ (by positivity),mul_add,mul_add,add_mul,add_mul]
  apply add_le_add (add_le_add _ _) _
  · linarith only [show (R:ℝ)^A * R * q₀^R ≤ B by simpa only [pow_succ] using h R]
  · apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2))
        (by positivity)) (by positivity)) (by positivity))
    rw [pow_add]
    field_simp
    norm_num
  · have h₂ := mul_le_mul_of_nonneg_left
      (show (R:ℝ)^(A+2)+1 ≤ 2*R^(A+2) by linarith only [hh]) (by positivity : 0 ≤ 2*C)
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h₂ (by positivity)) (by positivity)) (by positivity))
    rw [div_pow,pow_add (R:ℝ) (2*A) 3,pow_mul,pow_add]
    field_simp
    exact le_of_eq (by ring)

theorem translate (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b d m : ℕ), 1 ≤ d → 9*d ≤ m →
      ∀ f : ℤ → ℂ, Periodic (d+m) f → (∀ x, ‖f x‖ ≤ 1) →
        ∀ δ : ℤ, 3^m ∣ δ →
          ‖∑ w ∈ words b (d+m), test f δ (value w)‖ ≤ C/m^A * (2:ℝ)^b := by
  obtain ⟨C,hC,h⟩ := high (2*A+3)
  obtain ⟨D,hD,h₀⟩ := noise_bound A hC
  refine ⟨D,hD,?_⟩
  intro b d m hd hm f hp hf δ hδ
  have hr : 1 ≤ d+m := by omega
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  apply (sliced_test h hC.le (Nat.add_comm d m) hm hp hf hδ b
    (by positivity : 0 < (d+m)^(A+2))).trans
  rw [mul_left_comm,mul_comm (D/_)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (h₀ _ hr).trans
  exact div_le_div_of_nonneg_left hD.le (by positivity)
    (pow_le_pow_left₀ hm'.le (Nat.cast_le.mpr (by omega)) _)

#print axioms translate
end Bounds.Tao
