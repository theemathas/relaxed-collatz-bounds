import Bounds.LiftCredit

/-! The one-step resampling law with arbitrary inverse polynomial
error follows from the joint Fourier estimate. -/
noncomputable section
namespace Bounds.Resample
open Real Filter Finset Tao
open scoped Classical

variable {N d A z : ℕ} {D C ε : ℝ}

theorem average (hd : 1 ≤ d) (hε : 0 < ε)
    (hf : Full d ε (1/(d:ℝ)^A)) (f : ℕ → ℝ) (u : ℝ)
    (hu : ∑ s ∈ good d ε, prob d s * f s ≤ u) :
    ∃ s ∈ good d ε, min (f s) 1 ≤ u + 1/(d:ℝ)^A := by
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

theorem gain (hN : 2^(1000*d) ≤ N) (hd : 1 ≤ d) (hD : 0 < D)
    (hε : 0 < ε) (hm : Mix (A+1) D)
    (hg : 2*(d:ℝ)^A ≤ 2^d) (hf : Full d ε (1/(d:ℝ)^A))
    (ht : Full (9*d) ε (1/(d:ℝ)^A)) (h : ∀ s ∈ good d ε, Move C N d s) :
    ∃ s ∈ good d ε, fail C z N ≤ fail C z (nextN N d s) + (3+30*D)/(d:ℝ)^A := by
  have hs : good d ε ⊆ range (30*d) :=
    (filter_subset _ _).trans (range_mono (by omega))
  have hr : ∀ s ∈ good d ε, ∀ t ∈ good (9*d) ε, s+t < 30*d := by
    intro s hs t ht
    have := mem_range.mp (mem_filter.mp hs).1
    have := mem_range.mp (mem_filter.mp ht).1
    omega
  have hn : 0<N := lt_of_lt_of_le (by positivity) hN
  obtain ⟨s,h₁,h₂⟩ := average hd hε hf _ _ (lift_upper (D:=C) (z:=z) hm hn hd le_rfl hs hr)
  have hp : 0 ≤ fail C z (nextN N d s) := div_nonneg (Density.mass_nonneg ..) (by positivity)
  have hl : 1-2/(d:ℝ)^A-fail C z (nextN N d s) ≤ 1 := by
    linarith only [hp,show 0 ≤ 2/(d:ℝ)^A by positivity]
  have hu := le_trans (le_min (pass hN hd hg h₁ ht (h s h₁)) hl) h₂
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have he : ((30*d:ℕ):ℝ) * (D/((9*d:ℕ):ℝ)^(A+1)) ≤ 30*D/(d:ℝ)^A := by
    push_cast
    apply le_trans (b:=30*(d:ℝ)*(D/(d:ℝ)^(A+1)))
    · refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hD.le (by positivity)
        (pow_le_pow_left₀ hd'.le ?_ _)) (by positivity)
      linarith
    rw [pow_succ]
    exact le_of_eq (by field_simp)
  refine ⟨s,h₁,?_⟩
  rw [show (3+30*D)/(d:ℝ)^A = 2/(d:ℝ)^A + 1/(d:ℝ)^A + 30*D/(d:ℝ)^A by ring]
  linarith only [hu,he]

theorem law (h : Joint) (C : ℝ) : StepLaw C := by
  intro A ε he
  obtain ⟨D,hD,hm⟩ := h (A+1)
  refine ⟨3+30*D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1, high_scale.eventually (eventually_ge_atTop 1),
    high_scale.eventually (large A),high_scale.eventually (full A he)] with N hn hd hg hf z h
  exact gain (high_size N hn) hd hD he hm hg hf.1 hf.2 h

#print axioms law
end Bounds.Resample
