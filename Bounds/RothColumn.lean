import Bounds.RothTerms
import Mathlib.Tactic.FieldSimp

/-! Find a column that was differentiated little in all variables.
The same argument works when the rank is one. -/
noncomputable section
namespace Bounds.Roth
open Finset Real
open scoped Classical

variable {n r : ℕ} {d : Fin (n+1) → ℕ} {ε δ : ℝ}

private lemma size (hr : 0 < r) (he : 0 < ε) (he' : ε ≤ 1) :
    ε*r/2 ≤ ((univ.filter (fun k : Fin r => (k.val:ℝ) ≤ ε*r/2)).card:ℝ) := by
  let S := univ.filter (fun k : Fin r => (k.val:ℝ) ≤ ε*r/2)
  have hu : ε*r/2 < r := by
    have : (0:ℝ) < r := by exact_mod_cast hr
    linarith only [this,mul_le_mul_of_nonneg_right he' this.le]
  have hf := Nat.floor_le (by positivity : 0 ≤ ε*r/2)
  have hm : (range (⌊ε*r/2⌋₊+1)) ⊆ S.image Fin.val := by
    intro k hk
    have hk' : k ≤ ⌊ε*r/2⌋₊ := Nat.le_of_lt_succ (mem_range.mp hk)
    have h : (k:ℝ) ≤ ε*r/2 := (Nat.cast_le.mpr hk').trans hf
    have hkr : k < r := by exact_mod_cast h.trans_lt hu
    exact mem_image.mpr ⟨⟨k,hkr⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have hc : ⌊ε*r/2⌋₊+1 ≤ S.card := by
    simpa using (card_le_card hm).trans card_image_le
  exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hc)

theorem light_column (hd : ∀ i, 0 < d i) (hr : 0 < r) (he : 0 < ε) (he' : ε ≤ 1)
    (hδ : (n+1:ℝ)*δ < ε^2/4)
    (p : Fin r → Fin (n+1) → ℕ) (hp : ∀ i, (∑ k, (p k i:ℝ)) ≤ δ*r*d i) :
    ∃ k : Fin r, (k.val:ℝ) ≤ ε*r/2 ∧ ∀ i, (p k i:ℝ) ≤ ε*d i/2 := by
  let S := univ.filter (fun k : Fin r => (k.val:ℝ) ≤ ε*r/2)
  let w (i : Fin (n+1)) (k : Fin r) := (p k i:ℝ)/d i
  have hi (i) : (∑ k ∈ S, w i k) ≤ δ*r := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => by
      unfold w; positivity))
    unfold w
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul,← div_eq_mul_inv]
    exact (div_le_iff₀ (by exact_mod_cast hd i : (0:ℝ) < d i)).mpr (hp i)
  have ht : (∑ k ∈ S, ∑ i, w i k) < S.card*(ε/2) := by
    rw [sum_comm]
    apply lt_of_le_of_lt (sum_le_sum (fun i _ => hi i))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    have h₁ := mul_lt_mul_of_pos_right hδ (show (0:ℝ) < r by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (size hr he he') he.le
    change _ ≤ (S.card:ℝ)*ε at h₂
    linarith only [h₁,h₂]
  by_contra! h
  apply ht.not_ge
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro k hk
  obtain ⟨i,hi⟩ := h k (mem_filter.mp hk).2
  apply le_trans _ (single_le_sum (f:=fun i => w i k)
    (fun i _ => by unfold w; positivity) (mem_univ i))
  exact (le_div_iff₀ (by exact_mod_cast hd i : (0:ℝ) < d i)).mpr (by linarith only [hi])

theorem select (hd : ∀ i, 0 < d i) (hr : 0 < r) (hr' : r ≤ d (Fin.last n)+1)
    (he : 0 < ε) (he' : ε ≤ 1) (hδ : (n+1:ℝ)*δ < ε^2/4)
    (ht : ∀ i : Fin n, (d (Fin.last n):ℝ) ≤ ε*d i.castSucc)
    {j : Fin r → Fin n → ℕ} (hj : ∀ k i, j k i < r) (σ : Equiv.Perm (Fin r))
    (p : Fin r → Fin (n+1) → ℕ) (hp : ∀ i, (∑ k, (p k i:ℝ)) ≤ δ*r*d i) :
    ∃ k : Fin r, ∀ i, ((order j σ k i:ℝ)+p k i) ≤ 2*ε*d i := by
  obtain ⟨k,hk,hw⟩ := light_column hd hr he he' hδ p hp
  refine ⟨k,fun i => ?_⟩
  have ht' : (order j σ k i:ℝ) ≤ ε*d i := by
    cases i using Fin.lastCases with
    | last =>
      have h₁ : (r:ℝ) ≤ 2*d (Fin.last n) := by
        have := hd (Fin.last n)
        exact_mod_cast (show r ≤ 2*d (Fin.last n) by omega)
      simp only [order,Fin.snoc_last]
      linarith only [hk,mul_le_mul_of_nonneg_left h₁ he.le]
    | cast i =>
      simp only [order,Fin.snoc_castSucc]
      exact le_trans (by exact_mod_cast (show j (σ k) i ≤ d (Fin.last n) by
        have := hj (σ k) i; omega)) (ht i)
  linarith only [ht',hw i,Nat.cast_nonneg (α:=ℝ) (p k i)]

end Bounds.Roth
