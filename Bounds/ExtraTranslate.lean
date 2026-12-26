import Bounds.ExtraSlice
import Bounds.EntropyExtra
import Bounds.LadderTaoJoint

/-! Replace the extra e trits beyond the r occupied positions by
uniform independent trits. A fixed additional multiple of 3^r may
be included before the original test. -/

noncomputable section
namespace Bounds.Tao
open Finset

theorem extra_translate (hd : Decay) (A : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ (b e r : ℕ), 1 ≤ e → B*e ≤ r →
      ∀ f : ℤ → ℂ, Periodic (e+r) f → (∀ x, ‖f x‖ ≤ 1) →
        ∀ δ : ℤ, 3^r ∣ δ →
          ‖∑ w ∈ words b r, test f δ (value w)‖ ≤ C/r^A * (2:ℝ)^b := by
  obtain ⟨B,_,C,hC,h⟩ := extra hd (2*A+3)
  exact ⟨40*(B+1),by positivity,Extra.translate (A:=A) (B:=B) h hC⟩

private theorem res_extra (e r b : ℕ) (w : Word) :
    res (e+r) b w ≡ res r b w [MOD 3^r] :=
  res_iff.mpr ((res_mod (e+r) b w).of_dvd (pow_dvd_pow _ (by omega)))

private theorem extra_total (R b j r : ℕ) (g : ℕ → ℝ) :
    ∑ w ∈ words b r, test (liftTest R b g) (2^b*j) (value w) =
    (((∑ w ∈ words b r, g ((res R b w+j)%3^R)) -
      (∑ w ∈ words b r, g (res R b w)):ℝ):ℂ) := by
  simp only [test,lift_translate,Complex.ofReal_sub,Complex.ofReal_sum,sum_sub_distrib]
  rfl

theorem extra_projected (hd : Decay) (A : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ (b e r : ℕ), 1 ≤ e → B*e ≤ r →
      ∀ g : ℕ → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 1) → ∀ k : ℕ,
        (∑ w ∈ words b r, (∑ j ∈ range (3^e), g (res r b w + 3^r*j))/3^e)/2^b ≤
        (∑ w ∈ words b r, g ((res (e+r) b w + 3^r*k)%3^(e+r)))/2^b +
          C/(r:ℝ)^A := by
  obtain ⟨B,hB,C,hC,h⟩ := extra_translate hd A
  refine ⟨B,hB,2*C,by positivity,?_⟩
  intro b e r he hr g hg k
  let S := ∑ w ∈ words b r, g (res (e+r) b w)
  let F (j : ℕ) := ∑ w ∈ words b r, g ((res (e+r) b w + 3^r*j)%3^(e+r))
  have shift (j : ℕ) : |F j - S| ≤ C/r^A * (2:ℝ)^b := by
    have hu := h b e r he hr (liftTest (e+r) b g) (lift_period (e+r) b g)
      (lift_bound hg _ _) (2^b*(↑(3^r*j:ℕ)))
      (by push_cast;exact dvd_mul_of_dvd_right (dvd_mul_right ..) _)
    rw [extra_total (e+r) b (3^r*j),Complex.norm_real,Real.norm_eq_abs] at hu
    exact hu
  have step (j : ℕ) : F j ≤ F k+ (2*C)/(r:ℝ)^A*2^b := by
    rw [mul_div_assoc 2]
    linarith only [(abs_le.mp (shift j)).2,(abs_le.mp (shift k)).1]
  have heq (w : Word) :
      ∑ j ∈ range (3^e), g (res r b w + 3^r*j) =
      orbit e r g (res (e+r) b w) := (orbit_eq (res_extra ..) (res_lt ..) e g).symm
  simp_rw [heq]
  apply (div_le_iff₀ (by positivity)).mpr
  simp only [orbit,div_eq_mul_inv,←sum_mul]
  rw [sum_comm]
  have ht := sum_le_sum (s:=range (3^e)) fun j _ => step j
  rw [sum_const,nsmul_eq_mul,card_range] at ht
  apply le_trans (mul_le_mul_of_nonneg_right ht (by positivity))
  unfold F
  push_cast
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hr)
  field_simp
  exact le_of_eq (by ring)

#print axioms extra_translate
#print axioms extra_projected
end Bounds.Tao
