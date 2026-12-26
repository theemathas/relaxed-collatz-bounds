import Bounds.BasinStep
import Bounds.BasinClock

/-!
# Extracting a common amount of the two clock measures

The contribution of all other clocks is bounded below by the
least child density. A fixed fraction of the total weight is
available to couple two selected runs of central clocks.
-/
noncomputable section
namespace Bounds.Basin
open Real Finset Resample Filter
open scoped Classical

variable {d I u N : ℕ} {P : ℕ → Prop}

def Ready (d : ℕ) : Prop :=
  ∀ N : ℕ, 2^(1000*d) ≤ N → ∀ P, Stable P → ∀ l : ℝ, l ≤ 1 →
    l + (∑ s ∈ good d (1/10), prob d s * (freq P (nextN N d s) - l)) ≤
    freq P N + 1/(d:ℝ)^2

theorem ready_large : ∀ᶠ d : ℕ in atTop, Ready d := eventual_step

private theorem select_min (hd : 1 ≤ d) (f : ℕ → ℝ) :
    ∃ s ∈ good d (1/10), ∀ j ∈ good d (1/10), f s ≤ f j := by
  apply exists_min_image _ f
  refine ⟨2*d,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
  push_cast
  rw [sub_self,abs_zero]
  positivity

theorem minimum (hr : Ready d) (hd : 1 ≤ d) (hn : 2^(1000*d) ≤ N) (hp : Stable P) :
    ∃ s ∈ good d (1/10), freq P (nextN N d s) ≤ freq P N + 1/(d:ℝ)^2 := by
  obtain ⟨s,hs,h⟩ := select_min hd (fun t => freq P (nextN N d t))
  refine ⟨s,hs,(le_add_of_nonneg_right ?_).trans (hr N hn P hp _ (freq_le _ _))⟩
  exact sum_nonneg fun i hi => mul_nonneg (prob_nn ..) (sub_nonneg.mpr (h _ hi))

def marked (N d u i : ℕ) := nextN N d (2*d+(u+i))

theorem lower_clock (hr : Ready d) (hn : 2^(1000*d) ≤ N) (hp : Stable P)
    (hi : 0 < I) (hl : 100*I^2 ≤ d) (hu : d ≤ 800*I^2) (hj : u ≤ I) :
    ∃ s ∈ good d (1/10),
      (1-1/300)*freq P (nextN N d s) +
      1/(300*(I:ℝ)) * (∑ i ∈ range I, freq P (marked N d u i)) ≤
      freq P N + 1/(d:ℝ)^2 := by
  have hd : 1 ≤ d := by nlinarith
  obtain ⟨s,hs,h⟩ := select_min hd (fun t => freq P (nextN N d t))
  let l := freq P (nextN N d s)
  let g := fun i => 2*d+(u+i)
  have hg : (range I).image g ⊆ good d (1/10) := by
    intro i hv
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hv
    exact (central hi hl hu (show u+j ≤ 2*I by have := mem_range.mp hj';omega)).1
  refine ⟨s,hs,le_trans ?_ (hr N hn P hp l (freq_le ..))⟩
  have he : (1-1/300)*freq P (nextN N d s) +
      1/(300*(I:ℝ)) * (∑ i ∈ range I, freq P (marked N d u i)) =
      l + 1/(300*(I:ℝ)) * (∑ i ∈ range I, (freq P (marked N d u i) - l)) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range]
    change (1-1/300)*l + _ = _
    field_simp
    ring
  rw [he]
  apply add_le_add_right
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hg
    (fun i ht _ => mul_nonneg (prob_nn ..) (sub_nonneg.mpr (h i ht))))
  rw [sum_image (show Set.InjOn g _ by intro a _ b _ h; unfold g at h;omega),mul_sum]
  refine sum_le_sum fun i hi' => ?_
  obtain ⟨hc,hp'⟩ := central hi hl hu (show u+i ≤ 2*I by have := mem_range.mp hi';omega)
  exact mul_le_mul_of_nonneg_right hp' (sub_nonneg.mpr (h _ hc))

theorem common_width (d : ℕ) (hd : 100 ≤ d) :
    ∃ I : ℕ, 0 < I ∧ 100*I^2 ≤ d ∧ d ≤ 400*I^2 := by
  let I := Nat.sqrt d / 10
  have h : 100*I^2 ≤ d := by
    rw [show 100*I^2 = (10*I)*(10*I) by ring]
    exact Nat.le_sqrt.mp (Nat.mul_div_le ..)
  have hi : 0 < I := (Nat.one_le_div_iff (by decide)).mpr (Nat.le_sqrt.mpr hd)
  have hu : d < 10*(I+1)*(10*(I+1)) :=
    Nat.sqrt_lt.mp (Nat.lt_mul_div_succ _ (by decide))
  exact ⟨I,hi,h,by nlinarith⟩

end Bounds.Basin
