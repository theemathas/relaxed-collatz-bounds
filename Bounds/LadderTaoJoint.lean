import Bounds.LadderTaoPartition
import Bounds.LadderTaoEstimate

/-!
# Joint ternary mixing with the halving count retained

A word of d+m ordinary Syracuse iterates has Fourier-smooth high
trits in its affine offset, even after selecting the total number of
halvings. Replacing the high d trits by uniform trits leaves the low
m trits unchanged and decouples the initial d iterates.
-/

noncomputable section
namespace Bounds.Tao
open Finset

def liftTest (R b : ℕ) (g : ℕ → ℝ) (z : ℤ) : ℂ :=
  g (((i2 R)^b*z % (3:ℤ)^R).toNat)

theorem lift_period (R b : ℕ) (g : ℕ → ℝ) : Periodic R (liftTest R b g) := by
  intro a c h
  unfold liftTest
  exact congrArg (fun x : ℤ => (g x.toNat:ℂ)) (h.mul_left _).eq

theorem lift_bound {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (R b : ℕ) (z : ℤ) : ‖liftTest R b g z‖ ≤ 1 := by
  rw [liftTest,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hg _).1]
  exact (hg _).2

theorem lift_translate (R b j : ℕ) (g : ℕ → ℝ) (w : Word) :
    liftTest R b g (value w + 2^b*j) = g ((res R b w+j)%3^R) := by
  have h₁ : (i2 R)^b * ((value w:ℤ)+2^b*j) ≡
      (res R b w:ℤ)+j [ZMOD 3^R] := by
    rw [mul_add,←mul_assoc ((i2 R)^b) _ (j:ℤ),mul_comm ((i2 R)^b) ((2:ℤ)^b)]
    exact (res_inv R b w).symm.add (by simpa using (i2_norm R b).mul_right j)
  unfold liftTest
  rw [h₁.eq]
  congr 2

theorem lift_total (R b j : ℕ) (g : ℕ → ℝ) :
    ∑ w ∈ words b R, test (liftTest R b g) (2^b*j) (value w) =
    (((∑ w ∈ words b R, g ((res R b w+j)%3^R)) -
      (∑ w ∈ words b R, g (res R b w)):ℝ):ℂ) := by
  simp only [test,lift_translate,Complex.ofReal_sub,Complex.ofReal_sum,sum_sub_distrib]
  rfl

theorem projected (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b d m : ℕ), 1 ≤ d → 9*d ≤ m →
      ∀ g : ℕ → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 1) →
         (∑ w ∈ words b (d+m), orbit d m g (res (d+m) b w)/3^d)/2^b ≤
        (∑ w ∈ words b (d+m), g (res (d+m) b w))/2^b + C/(m:ℝ)^A := by
  obtain ⟨C,hC,h⟩ := translate A
  refine ⟨C,hC,?_⟩
  intro b d m hd hm g hg
  let S := ∑ w ∈ words b (d+m), g (res (d+m) b w)
  have step (j : ℕ) :
      (∑ w ∈ words b (d+m), g ((res (d+m) b w+3^m*j)%3^(d+m))) ≤
       S+C/(m:ℝ)^A*2^b := by
    have hu := h b d m hd hm (liftTest (d+m) b g) (lift_period (d+m) b g)
      (lift_bound hg _ _) (2^b*(↑(3^m*j:ℕ)))
      (by push_cast;exact dvd_mul_of_dvd_right (dvd_mul_right ..) _)
    rw [lift_total (d+m) b (3^m*j),Complex.norm_real,Real.norm_eq_abs] at hu
    unfold S
    linarith only [(le_abs_self _).trans hu]
  apply (div_le_iff₀ (by positivity)).mpr
  simp only [orbit,div_eq_mul_inv,←sum_mul]
  rw [sum_comm]
  have ht := sum_le_sum (s:=range (3^d)) fun j _ => step j
  rw [sum_const,nsmul_eq_mul,card_range] at ht
  apply le_trans (mul_le_mul_of_nonneg_right ht (by positivity))
  unfold S
  push_cast
  field_simp
  exact le_of_eq (by ring)

theorem joint : Joint := by
  intro A
  obtain ⟨C,hC,h⟩ := projected A
  exact ⟨C,hC,fun b d m hd hm g hg =>
    (project b hd (by omega : 0<m) g (fun i => (hg i).1)).trans (h b d m hd hm g hg)⟩

#print axioms joint
end Bounds.Tao
