import Bounds.AggregateRecords

/-! At least b/100 distinct possible cuts lie in the middle 98%
of any path with nonnegative saving, at horizons b ≥ 1000. -/

namespace Bounds.Aggregate
open Density Real Finset

variable {X : ℝ} {x a b y e j : ℕ}

def middle (b : ℕ) := (range b).filter fun j => b ≤ 100*j ∧ b ≤ 100*(b-j)

theorem mid_iff : j ∈ middle b ↔ j < b ∧ b ≤ 100*j ∧ b ≤ 100*(b-j) := by
  simp [middle]

theorem mid_card (b : ℕ) : (middle b).card ≤ b :=
  (card_filter_le ..).trans (card_range _).le

theorem full_gain (ha : 2*a ≤ b) : (↑(b/12:ℕ):ℝ)*(2*log 2) ≤ -log (slope a b) := by
  have h := log_lt_log (by norm_num : (0:ℝ)<3^3) (by norm_num : (3:ℝ)^3<2^5)
  rw [log_pow,log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have h₁ : 2*(a:ℝ) ≤ b := by exact_mod_cast ha
  have hd : 12*(↑(b/12:ℕ):ℝ) ≤ b := by exact_mod_cast Nat.mul_div_le b 12
  rw [slope_log]
  linarith only [mul_le_mul_of_nonneg_right h₁ h₂.le,
    mul_le_mul_of_nonneg_right hd h₂.le,mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg a)]

theorem mid_filter {S : Finset ℕ} (hS : ∀ j ∈ S, j ≤ b) :
    S.card ≤ (S ∩ middle b).card + 2*(b/100+1) := by
  let R := range (b/100+1)
  have hs : S ⊆ (S ∩ middle b) ∪ (R ∪ R.image (b-·)) := by
    intro j hj
    have := hS j hj
    by_cases h : j ∈ middle b
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hj,h⟩))
    apply mem_union.mpr
    right
    apply mem_union.mpr
    rw [mid_iff] at h
    by_cases hj' : j < b/100+1
    · exact .inl (mem_range.mpr hj')
    exact .inr (mem_image.mpr ⟨b-j,mem_range.mpr (by omega),by omega⟩)
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply (card_union_le _ _).trans
  have hR : R.card = b/100+1 := card_range _
  have ht : (R.image (b-·)).card ≤ R.card := card_image_le
  omega

theorem many_cuts (p : Trace x a b y e) (hx : X ≤ x) (hx' : (x:ℝ) ≤ X+200)
    (ha : 2*a ≤ b) (hb : 1000 ≤ b) :
    ∃ S : Finset ℕ, S ⊆ middle b ∧ b ≤ 100*S.card ∧ ∀ j ∈ S, Cut X x a b y e j := by
  obtain ⟨T,hT,hc⟩ := crossings p hx (full_gain ha)
  have ht := mid_filter (b:=b) (S:=T) (fun j hj => (hT j hj).2.1)
  have h : 200*(b/12) ≤ 200*T.card + 200 + 2*a := by
    exact_mod_cast (show 200*(↑(b/12:ℕ):ℝ) ≤ 200*T.card+200+2*a by linarith only [hc,hx'])
  exact ⟨T ∩ middle b,inter_subset_right,by omega,
    fun j hj => (hT j (mem_inter.mp hj).1).2.2⟩

end Bounds.Aggregate
