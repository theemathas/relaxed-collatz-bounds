import Mathlib.Analysis.MeanInequalities

/-! A finite cardinality form of Shearer's inequality. The observations need
only determine each covered coordinate, allowing for alternative encodings. -/

namespace Bounds.Entropy
open Finset

variable {α β γ ι κ : Type*}

private lemma prod_le_pow_of_sum_le {E : Finset κ} {z : κ → ℝ} {b : ℝ}
    (hz : ∀ j ∈ E, 0 ≤ z j) (hs : ∑ j ∈ E, z j ≤ b * E.card) :
    ∏ j ∈ E, z j ≤ b ^ E.card := by
  by_cases hE : E.card = 0
  · simp [card_eq_zero.mp hE]
  have hpos : (0 : ℝ) < E.card := by exact_mod_cast Nat.pos_of_ne_zero hE
  have havg := Real.geom_mean_le_arith_mean E (fun _ => 1) z
    (fun _ _ => zero_le_one) (by simpa using hpos) hz
  simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one] at havg
  have hp := prod_nonneg hz
  have h := pow_le_pow_left₀ (Real.rpow_nonneg hp _)
    (havg.trans ((div_le_iff₀ hpos).2 hs)) E.card
  rwa [Real.rpow_inv_natCast_pow hp hE] at h

/-- There is a row of a nonnegative matrix whose product is controlled by
its row weight, given bounds on the column sums and a probability vector. -/
private lemma exists_small_prod {Y : Finset β} {E : Finset κ}
    (hY : Y.Nonempty) {w : β → ℝ} {z : β → κ → ℝ}
    (hw : ∑ y ∈ Y, w y = 1)
    (hz : ∀ y ∈ Y, ∀ j ∈ E, 0 ≤ z y j)
    (hs : ∀ j ∈ E, ∑ y ∈ Y, z y j ≤ 1) :
    ∃ y ∈ Y, ∏ j ∈ E, z y j ≤ (w y) ^ E.card := by
  obtain ⟨y, hy, h⟩ : ∃ y ∈ Y, ∑ j ∈ E, z y j ≤ w y * E.card := by
    by_contra! hn
    have ha := sum_lt_sum_of_nonempty hY hn
    rw [← sum_mul, hw, one_mul, sum_comm] at ha
    have hb := sum_le_sum hs
    simpa using ha.trans_le hb
  exact ⟨y, hy, prod_le_pow_of_sum_le (hz _ hy) h⟩

variable [DecidableEq β] [DecidableEq γ]

private lemma sum_card_observations_le {A : Finset α} {f : α → β} {g : α → γ}
    (h : ∀ x ∈ A, ∀ y ∈ A, g x = g y → f x = f y) :
    ∑ b ∈ A.image f, ((A.filter fun x => f x = b).image g).card ≤ (A.image g).card := by
  let P b := (A.filter fun x => f x = b).image g
  have hd : (↑(A.image f) : Set β).PairwiseDisjoint P := by
    intro b _ c _ hbc
    apply Finset.disjoint_left.mpr
    intro z hb hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    obtain ⟨y, hy, he⟩ := mem_image.mp hc
    obtain ⟨hx, hxb⟩ := mem_filter.mp hx
    obtain ⟨hy, hyc⟩ := mem_filter.mp hy
    exact hbc (hxb.symm.trans ((h _ hx _ hy he.symm).trans hyc))
  rw [← card_biUnion hd]
  apply card_le_card
  intro z hz
  obtain ⟨b, _, hb⟩ := mem_biUnion.mp hz
  exact image_subset_image (filter_subset _ _) hb

/-- For a coordinate observed by at least `k` projections, one of its
fibers loses no more in relative code size (to power `k`) than the
product of the relative sizes of the projections. -/
private lemma exists_fiber {A : Finset α} (hA : A.Nonempty)
    (f : α → β) (g : κ → α → γ) (J : Finset κ)
    {E : Finset κ} (hE : E ⊆ J) {k : ℕ} (hk : k ≤ E.card)
    (h : ∀ j ∈ E, ∀ x ∈ A, ∀ y ∈ A, g j x = g j y → f x = f y) :
    ∃ B : Finset α, B.Nonempty ∧ B ⊆ A ∧ (∀ x ∈ B, ∀ y ∈ B, f x = f y) ∧
      A.card ^ k * (∏ j ∈ J, (B.image (g j)).card) ≤
      B.card ^ k * (∏ j ∈ J, (A.image (g j)).card) := by
  classical
  let Y := A.image f
  let F b := A.filter fun x => f x = b
  let w (b : β) : ℝ := ((F b).card : ℝ) / A.card
  let z (b : β) (j : κ) : ℝ := (((F b).image (g j)).card : ℝ) / (A.image (g j)).card
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  have hq (j : κ) : 0 < ((A.image (g j)).card : ℝ) := by
    exact_mod_cast card_pos.mpr (hA.image _)
  have hw : ∑ b ∈ Y, w b = 1 := by
    unfold w
    rw [← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise
      (show Set.MapsTo f ↑A ↑Y from fun x hx => mem_image_of_mem f hx)]
    exact div_self hp.ne'
  have hz (b : β) (j : κ) : 0 ≤ z b j := by unfold z; positivity
  have hs (j : κ) (hj : j ∈ E) : ∑ b ∈ Y, z b j ≤ 1 := by
    unfold z Y F
    rw [← sum_div, ← Nat.cast_sum, div_le_iff₀ (hq j), one_mul]
    exact_mod_cast sum_card_observations_le (h j hj)
  obtain ⟨b, hb, he⟩ := exists_small_prod (hA.image f) hw
    (fun b _ j _ => hz b j) hs
  have hsub : F b ⊆ A := filter_subset _ _
  have hmon : w b ≤ 1 := by
    unfold w
    rw [div_le_iff₀ hp, one_mul]
    exact_mod_cast card_le_card hsub
  have hprod : ∏ j ∈ J, z b j ≤ w b ^ k := by
    have hle : ∏ j ∈ J \ E, z b j ≤ 1 := by
      apply prod_le_one (fun j _ => hz b j)
      intro j _
      unfold z
      rw [div_le_iff₀ (hq j), one_mul]
      exact_mod_cast card_le_card (image_subset_image (f := g j) hsub)
    rw [← prod_sdiff hE]
    refine (mul_le_of_le_one_left (prod_nonneg fun j _ => hz b j) hle).trans ?_
    exact he.trans (pow_le_pow_of_le_one (by unfold w; positivity) hmon hk)
  refine ⟨F b, ?_, hsub, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    exact ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  · intro x hx y hy
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  · unfold z w at hprod
    rw [prod_div_distrib, div_pow, div_le_div_iff₀
      (prod_pos fun j _ => hq j) (pow_pos hp _), mul_comm _ ((A.card : ℝ)^k)] at hprod
    exact_mod_cast hprod

/-- Shearer's inequality for finite codes. The coordinates `f` distinguish
the members of the code `A`, while at least `k` maps `g` determine each
individual coordinate. -/
theorem shearer {I : Finset ι} {J : Finset κ} {k : ℕ}
    (f : ι → α → β) (g : κ → α → γ) {A : Finset α} (hA : A.Nonempty)
    (hinj : ∀ x ∈ A, ∀ y ∈ A, (∀ i ∈ I, f i x = f i y) → x = y)
    (hcover : ∀ i ∈ I, ∃ E ⊆ J, k ≤ E.card ∧
      ∀ j ∈ E, ∀ x ∈ A, ∀ y ∈ A, g j x = g j y → f i x = f i y) :
    A.card ^ k ≤ ∏ j ∈ J, (A.image (g j)).card := by
  classical
  induction I using Finset.induction_on generalizing A with
  | empty =>
    have h1 : A.card = 1 := by
      have hlo := card_pos.mpr hA
      have hhi : A.card ≤ 1 := card_le_one.mpr
        fun x hx y hy => hinj x hx y hy (by simp)
      omega
    rw [h1, one_pow]
    exact one_le_prod' fun j _ => card_pos.mpr (hA.image _)
  | @insert i I _ ih =>
    obtain ⟨E, hE, hk, h⟩ := hcover i (mem_insert_self _ _)
    obtain ⟨B, hB, hsub, heq, hle⟩ := exists_fiber hA (f i) g J hE hk h
    have hb : B.card ^ k ≤ ∏ j ∈ J, (B.image (g j)).card := by
      apply ih hB
      · intro x hx y hy hxy
        apply hinj _ (hsub hx) _ (hsub hy)
        intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · exact heq _ hx _ hy
        · exact hxy _ hu
      · intro u hu
        obtain ⟨D, hd, hk', hd'⟩ := hcover u (mem_insert_of_mem hu)
        exact ⟨D, hd, hk', fun j hj x hx y hy => hd' j hj x (hsub hx) y (hsub hy)⟩
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (card_pos.mpr hB) k)
    rw [mul_comm _ (A.card ^ k)]
    exact (Nat.mul_le_mul_left _ hb).trans hle

end Bounds.Entropy
