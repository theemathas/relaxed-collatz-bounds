import Bounds.LadderClockFull
import Bounds.LadderTaoJoint

/-!
# Comparing two different clock slopes

Only the first d-up window needs the variable tolerance. For the
remaining 9d comparison ups we retain the fixed wide window.
-/

noncomputable section
namespace Bounds.Clock
open Real Filter Finset Resample Prefix
open scoped Classical

variable {N d m t s z : ℕ} {C D ε δ B : ℝ}

def Shift (C D : ℝ) (N d s : ℕ) : Prop :=
  ∀ t : ℕ, log (nextN N d s) / 10 ≤ t → (t:ℝ) ≤ D * log (nextN N d s) →
    log N / 10 ≤ (d:ℝ)+s+t ∧ (d:ℝ)+s+t ≤ C * log N

theorem shift_hit (h : Shift C D N d s) (ht : (t:ℝ)+m ≤ log (nextN N d s) / 10)
    {x : ℕ} (hv : hit D (nextN N d s) z x) :
    land N (d+m) z C (s+t) (ordinary^[t+m] (2*x+1)) := by
  obtain ⟨l,h₁,h₂,h₃⟩ := hv
  obtain ⟨hl,hu⟩ := h l h₁ h₂
  have he : t+m ≤ l := by exact_mod_cast ht.trans h₁
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he
  refine ⟨k,?_,?_,?_⟩
  · push_cast at hl ⊢; linarith only [hl]
  · push_cast at hu ⊢; linarith only [hu]
  rw [add_comm (t+m),Function.iterate_add_apply] at h₃
  exact h₃

theorem lost (hm : 0 < m) (h : Shift C D N d s) {T : Finset ℕ}
    (ht : ∀ t ∈ T, (t:ℝ)+m ≤ log (nextN N d s) / 10) :
    Resample.lost N d m z C T s ≤ fail D z (nextN N d s) := by
  let M := nextN N d s
  let P := fun x => ¬ hit D M z x
  have h₀ := Resample.count (N:=M) (r:=m) (c:=d) (J:=fun t => span N (s+t)) (S:=T)
    (P:=fun t y => ¬land N (d+m) z C (s+t) y) (Q:=P) hm
    (fun _ _ _ hj => fit_next hj)
    (fun t h' _ hp hv => hp (shift_hit h (ht t h') hv))
  simp only [Resample.lost,partMass,←mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left h₀ (by unfold weight; positivity))
  change weight N d s * Density.mass M P ≤ Density.mass M P / M
  by_cases hM : M=0
  · simp [hM,Density.mass]
  rw [le_div_iff₀ (by positivity),mul_right_comm]
  exact mul_le_of_le_one_left (Density.mass_nonneg ..) (weight_le ..)

theorem pick (hd : 1 ≤ d) (hε : 0 < ε)
    (hf : Full d ε δ) (f : ℕ → ℝ) (u : ℝ)
    (hu : ∑ s ∈ good d ε, prob d s * f s ≤ u) :
    ∃ s ∈ good d ε, min (f s) 1 ≤ u + δ := by
  have hn : (good d ε).Nonempty := by
    refine ⟨2*d,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    push_cast
    rw [sub_self,abs_zero]
    positivity
  obtain ⟨s,hs,h⟩ := exists_min_image _ f hn
  have h₁ : (∑ s ∈ good d ε, prob d s) * min (f s) 1 ≤ u := by
    rw [sum_mul]
    apply le_trans _ hu
    exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (min_le_of_left_le (h _ ht)) (prob_nn ..)
  refine ⟨s,hs,?_⟩
  have h₂ : 0 ≤ 1 - ∑ s ∈ good d ε, prob d s := sub_nonneg.mpr (clock_upper ..)
  unfold Full at hf
  linarith only [h₁,hf,mul_le_mul_of_nonneg_left (min_le_right (f s) 1) h₂]

theorem choose (hN : 2^(1000*d) ≤ N) (hd : 1 ≤ d)
    (hm : Mix 4 B) (hg : 2*(d:ℝ)^3 ≤ 2^d)
    (hf : Full d ε δ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (ht : Full (9*d) 1 (1/(d:ℝ)^3)) (C : ℝ) (z : ℕ) :
    ∃ s ∈ good d ε, ∀ D : ℝ, Shift C D N d s →
      fail C z N ≤ fail D z (nextN N d s) + δ + (2+30*B/9^4)/(d:ℝ)^3 := by
  have hs : good d ε ⊆ range (30*d) := (filter_subset _ _).trans (range_mono (by omega))
  have hr : ∀ s ∈ good d ε, ∀ t ∈ good (9*d) 1, s+t < 30*d := by
    intro s hs t ht
    have := mem_range.mp (mem_filter.mp hs).1
    have := mem_range.mp (mem_filter.mp ht).1
    omega
  have hn : 0<N := lt_of_lt_of_le (by positivity) hN
  obtain ⟨s,h₁,h₂⟩ := pick hd hε hf _ _ (lift_upper (D:=C) (z:=z) hm hn hd le_rfl hs hr)
  refine ⟨s,h₁,?_⟩
  intro D hh
  have h₃ : s ∈ good d 1 := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h₁
    exact mem_filter.mpr ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right hε' (by positivity))⟩
  have hpass : 1 - 2/(d:ℝ)^3 - fail D z (nextN N d s) ≤
      credit N d (9*d) z C (good (9*d) 1) s :=
    sub_le_iff_le_add.mpr ((deficit N d s z C 1 hN hd hg h₃ ht).trans
      (add_le_add_right (lost (by omega) hh (fun _ hu => in_time hN h₃ hu)) _))
  have hp : 0 ≤ fail D z (nextN N d s) := div_nonneg (Density.mass_nonneg ..) (by positivity)
  have hl : 1-2/(d:ℝ)^3-fail D z (nextN N d s) ≤ 1 := by
    linarith only [hp,show 0 ≤ 2/(d:ℝ)^3 by positivity]
  have hu := le_trans (le_min hpass hl) h₂
  have he : ((30*d:ℕ):ℝ) * (B/((9*d:ℕ):ℝ)^4) = (30*B/9^4)/(d:ℝ)^3 := by
    push_cast
    field_simp
  rw [he] at hu
  rw [add_div]
  linarith only [hu]

end Bounds.Clock
