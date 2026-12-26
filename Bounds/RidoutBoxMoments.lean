import Bounds.RidoutBoxBasic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Low binomial moments suffice, even for orders outside the box. -/

noncomputable section
namespace Bounds.Ridout
open Finset

variable {n : ℕ} {d : Fin n → ℕ}

private theorem split_bin (x h : ℕ) :
    (x:ℤ) * x.choose h =
      h * (x.choose h:ℤ) + ((h:ℤ)+1) * x.choose (h+1) := by
  by_cases hh : h ≤ x
  · have he : (x.choose (h+1):ℤ) * (h+1) = (x.choose h:ℤ) * ((x:ℤ)-h) := by
      rw [←Nat.cast_sub hh]
      exact_mod_cast Nat.choose_succ_right_eq x h
    linarith
  simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hh),
    Nat.choose_eq_zero_of_lt (show x < h+1 by omega)]

private def powerBin (v : Box d) (j h : Fin n → ℕ) : ℤ :=
  ∏ i, (((v i).val:ℤ)^j i * (Nat.choose (v i).val (h i):ℤ))

private def lower (j : Fin n → ℕ) (i : Fin n) : Fin n → ℕ :=
  fun k => if k=i then j i-1 else j k

private def raise (h : Fin n → ℕ) (i : Fin n) : Fin n → ℕ :=
  fun k => if k=i then h i+1 else h k

private theorem split_powerBin (v : Box d) (j h : Fin n → ℕ) (i : Fin n)
    (hi : 0 < j i) :
    powerBin v j h =
      h i * powerBin v (lower j i) h +
      ((h i:ℤ)+1) * powerBin v (lower j i) (raise h i) := by
  let p (a b : Fin n → ℕ) :=
    ∏ k ∈ univ.erase i, ((v k).val:ℤ)^(a k) * Nat.choose (v k).val (b k)
  have hp₁ : p (lower j i) h = p j h := by
    apply prod_congr rfl
    intro k hk
    simp [lower,(mem_erase.mp hk).1]
  have hp₂ : p (lower j i) (raise h i) = p j h := by
    apply prod_congr rfl
    intro k hk
    simp [lower,raise,(mem_erase.mp hk).1]
  have hp (a b) : powerBin v a b =
      p a b * (((v i).val:ℤ)^(a i) * Nat.choose (v i).val (b i)) :=
    (prod_erase_mul _ _ (mem_univ i)).symm
  rw [hp,hp,hp,hp₁,hp₂]
  have hh : ((v i).val:ℤ)^(j i) = ((v i).val:ℤ)^(j i-1)*(v i).val := by
    rw [←pow_succ,Nat.sub_add_cancel hi]
  simp only [lower,raise,ite_true,hh]
  rw [mul_assoc (((v i).val:ℤ)^(j i-1)),split_bin]
  ring

private theorem vanish {c : Box d → ℤ} {M : ℝ} {g : Fin n → ℝ}
    (hg : ∀ i, 0 ≤ g i)
    (hz : ∀ w : Box d, (∑ i, ((w i).val:ℝ)/d i * g i) ≤ M →
      ∑ v, c v * (↑(∏ i, (v i).val.choose (w i).val):ℤ) = 0)
    (j h : Fin n → ℕ) (hm : (∑ i, ((j i:ℝ)+h i)/d i * g i) ≤ M) :
    ∑ v, c v * powerBin v j h = 0 := by
  classical
  by_cases he : ∀ i, j i = 0
  · by_cases hb : ∀ i, h i ≤ d i
    · let w : Box d := fun i => ⟨h i,Nat.lt_succ_of_le (hb i)⟩
      have hw : (∑ i, ((w i).val:ℝ)/d i * g i) ≤ M := by simpa [he,w] using hm
      simpa [he,w,powerBin] using hz w hw
    · push Not at hb
      obtain ⟨i,hi⟩ := hb
      apply sum_eq_zero
      intro v _
      have hh : (v i).val < h i := lt_of_le_of_lt (Nat.le_of_lt_succ (v i).isLt) hi
      have hx : powerBin v j h = 0 := by
        apply prod_eq_zero (mem_univ i)
        simp [Nat.choose_eq_zero_of_lt hh]
      simp [hx]
  push Not at he
  obtain ⟨i,hi'⟩ := he
  have hi := Nat.pos_of_ne_zero hi'
  have hm₁ : (∑ k, (((lower j i) k:ℝ)+h k)/d k * g k) ≤ M := by
    refine le_trans (sum_le_sum (fun k _ => ?_)) hm
    apply mul_le_mul_of_nonneg_right _ (hg k)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply add_le_add_left
    norm_cast
    by_cases hk : k=i <;> simp [lower,hk]
  have hm₂ : (∑ k, (((lower j i) k:ℝ)+(raise h i) k)/d k * g k) ≤ M := by
    refine le_trans (sum_le_sum (fun k _ => ?_)) hm
    apply mul_le_mul_of_nonneg_right _ (hg k)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    norm_cast
    by_cases hk : k=i
    · subst k
      simp only [lower,raise,ite_true]
      omega
    simp [lower,raise,hk]
  have h₁ := vanish hg hz (lower j i) h hm₁
  have h₂ := vanish hg hz (lower j i) (raise h i) hm₂
  calc
    _ = (h i:ℤ)*(∑ v, c v * powerBin v (lower j i) h) +
        ((h i:ℤ)+1)*(∑ v, c v * powerBin v (lower j i) (raise h i)) := by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro v _
      rw [split_powerBin v j h i hi]
      ring
    _ = 0 := by rw [h₁,h₂]; ring
termination_by ∑ i, j i
decreasing_by
  all_goals
    rw [←sum_erase_add _ _ (mem_univ i),←sum_erase_add _ j (mem_univ i)]
    have hh : ∑ k ∈ univ.erase i, lower j i k = ∑ k ∈ univ.erase i, j k := by
      apply sum_congr rfl
      intro k hk
      simp [lower,(mem_erase.mp hk).1]
    rw [hh]
    simp only [lower,ite_true]
    omega

theorem moments {c : Box d → ℤ} {M : ℝ} {g : Fin n → ℝ}
    (hg : ∀ i, 0 ≤ g i)
    (hz : ∀ w : Box d, (∑ i, ((w i).val:ℝ)/d i * g i) ≤ M →
      ∑ v, c v * (↑(∏ i, (v i).val.choose (w i).val):ℤ) = 0)
    (j h : Fin n → ℕ) (hm : (∑ i, ((j i:ℝ)+h i)/d i * g i) ≤ M) :
    ∑ v, c v * ∏ i, (((v i).val:ℤ)^j i * (Nat.choose (v i).val (h i):ℤ)) = 0 :=
  vanish hg hz j h hm

end Bounds.Ridout
