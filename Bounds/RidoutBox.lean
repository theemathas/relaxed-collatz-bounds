import Bounds.RidoutBoxMoments
import Mathlib.Data.Nat.Choose.Bounds
import Bounds.RidoutBoxNull
import Bounds.RidoutBoxVariance
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! A bounded nonzero auxiliary array supported in two weighted strips.
Its moments vanish below the prescribed weighted index. -/

noncomputable section
namespace Bounds.Ridout
open Finset

variable {n : ℕ} {d : Fin n → ℕ} {ε : ℝ}

private theorem support (hd : ∀ i, 0 < d i) (he : 0 < ε) (hn : 10 ≤ ε^2*n)
    (a b g : Fin n → ℝ) (ha : ∀ i, a i ∈ Set.Icc 0 1)
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (hg : ∀ i, g i ∈ Set.Icc 0 1) :
    ∃ U V : Finset (Box d), 2*V.card < U.card ∧
      (∀ v ∈ U, |score a v| ≤ ε*n ∧ |score b v| ≤ ε*n) ∧
      ∀ w : Box d, (∑ i, ((w i).val:ℝ)/d i * g i) ≤
        (∑ i, g i)/2 - ε*n → w ∈ V := by
  classical
  let P (t : Fin n → ℝ) := univ.filter (fun v : Box d => ε*n ≤ |score t v|)
  have hh (t : Fin n → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1) :
      10 * (P t).card ≤ Fintype.card (Box d) :=
    atypical hd ht he hn (P t) (fun _ hv => (mem_filter.mp hv).2)
  refine ⟨univ \ (P a ∪ P b), P g, ?_, ?_, ?_⟩
  · have hp : 0 < Fintype.card (Box d) :=
      Fintype.card_pos_iff.mpr ⟨fun i => ⟨0,Nat.succ_pos (d i)⟩⟩
    have hu := card_union_le (P a) (P b)
    have he' := card_sdiff_add_card_eq_card (subset_univ (P a ∪ P b))
    rw [card_univ] at he'
    have h₁ := hh a ha
    have h₂ := hh b hb
    have h₃ := hh g hg
    omega
  · intro v hv
    have hu := (mem_sdiff.mp hv).2
    exact ⟨le_of_not_ge fun h => hu (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)),
      le_of_not_ge fun h => hu (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))⟩
  · intro w hw
    apply mem_filter.mpr
    refine ⟨mem_univ _, le_trans ?_ (neg_le_abs _)⟩
    simp only [score,center,sub_mul,sum_sub_distrib,←mul_sum]
    linarith only [hw]

def boxBound (d : Fin n → ℕ) := Fintype.card (Box d) * (∏ i, 2^d i) + 2

theorem box_exact (hd : ∀ i, 0 < d i) (he : 0 < ε) (hn : 10 ≤ ε^2*n) :
    ∀ a b g : Fin n → ℝ, (∀ i, a i ∈ Set.Icc 0 1) →
      (∀ i, b i ∈ Set.Icc 0 1) → (∀ i, g i ∈ Set.Icc 0 1) →
      ∃ c : Box d → ℤ, c ≠ 0 ∧ (∀ v, (c v).natAbs ≤ boxBound d) ∧
        (∀ v, c v ≠ 0 →
          |∑ i, ((↑(v i).val:ℝ)/d i - 1/2)*a i| ≤ ε*n ∧
          |∑ i, ((↑(v i).val:ℝ)/d i - 1/2)*b i| ≤ ε*n) ∧
        ∀ j h : Fin n → ℕ, (∑ i, ((j i:ℝ)+h i)/d i * g i) ≤ (∑ i, g i)/2 - ε*n →
          ∑ v, c v * ∏ i, (((v i).val:ℤ)^j i * (Nat.choose (v i).val (h i):ℤ)) = 0 := by
  let H := ∏ i, 2^d i
  let f (v w : Box d) := ∏ i, Nat.choose (v i).val (w i).val
  have hf (v w : Box d) : f v w ≤ H := by
    apply prod_le_prod' (fun i _ => ?_)
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_lt_succ (v i).isLt))
  intro a b g ha hb hg
  obtain ⟨U,V,hUV,hu,hv⟩ := support hd he hn a b g ha hb hg
  obtain ⟨c,hc,hb',hu',hv'⟩ := null_box U V hUV f hf
  refine ⟨c,hc,hb',fun v h => hu v (hu' v h),?_⟩
  exact moments (fun i => (hg i).1) (fun w hw => hv' w (hv w hw))

/-- The coefficient bound depends only on the integral degree box. -/
theorem box (hd : ∀ i, 0 < d i) (he : 0 < ε) (hn : 10 ≤ ε^2*n) :
    ∃ C : ℕ, ∀ a b g : Fin n → ℝ, (∀ i, a i ∈ Set.Icc 0 1) →
      (∀ i, b i ∈ Set.Icc 0 1) → (∀ i, g i ∈ Set.Icc 0 1) →
      ∃ c : Box d → ℤ, c ≠ 0 ∧ (∀ v, (c v).natAbs ≤ C) ∧
        (∀ v, c v ≠ 0 →
          |∑ i, ((↑(v i).val:ℝ)/d i - 1/2)*a i| ≤ ε*n ∧
          |∑ i, ((↑(v i).val:ℝ)/d i - 1/2)*b i| ≤ ε*n) ∧
        ∀ j h : Fin n → ℕ, (∑ i, ((j i:ℝ)+h i)/d i * g i) ≤ (∑ i, g i)/2 - ε*n →
          ∑ v, c v * ∏ i, (((v i).val:ℤ)^j i * (Nat.choose (v i).val (h i):ℤ)) = 0 :=
  ⟨boxBound d,box_exact hd he hn⟩

#print axioms box

end Bounds.Ridout
