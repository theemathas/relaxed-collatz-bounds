import Bounds.BasinTubeBand

/-!
# Uniform slope intervals for optimal continuations

For any fixed positive width and loss the same horizon suffices
for every upper endpoint in [0, μ], even one depending on the
prefix. At zero the interval takes all continuations with no
additional ups.
-/
noncomputable section
namespace Bounds.BasinMean
open Density Real Filter
open scoped Classical Topology

theorem envelope_gain {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, δ ≤ p → p ≤ μ →
      c ≤ envelope p - envelope (p-δ) := by
  by_cases hh : δ ≤ μ
  · have hm := (negative_iff (sub_nonneg.mpr hh)).mpr (sub_lt_self μ hδ)
    refine ⟨δ * (-envelope (μ-δ)), mul_pos hδ (neg_pos.mpr hm),?_⟩
    intro p hp hq
    have hz := sub_nonneg.mpr hp
    have hd : δ ≤ 1 := by linarith only [hh,μ_half]
    have hi := envelope_mix hz μ_nonneg hδ.le hd
    rw [envelope_zero le_rfl,mul_zero,add_zero] at hi
    have ht : (1-δ)*(p-δ)+δ*μ ≤ p := by
      linarith only [mul_le_mul_of_nonneg_left
        (show μ-(p-δ) ≤ 1 by linarith only [hz,μ_half]) hδ.le]
    have hl := hi.trans (envelope_mono
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hd) hz) (mul_nonneg hδ.le μ_nonneg)) ht)
    have hu := envelope_mono hz (sub_le_sub hq (le_refl δ))
    linarith only [hl,mul_le_mul_of_nonneg_left hu hδ.le]
  exact ⟨1,zero_lt_one,fun p hp hq => (hh (hp.trans hq)).elim⟩

private def upto (i n d : ℕ) (p : ℝ) :=
  mass (2^n) (fun x => (count i n d x:ℝ) ≤ p*n)

private theorem upto_eq (i n d : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    upto i n d p = extensions i n d ⌊p*n⌋₊ := by
  unfold extensions upto
  congr 1
  funext x
  rw [← Nat.le_floor_iff (by positivity)]
  unfold count
  exact propext (by omega)

private theorem upto_pos (i n d : ℕ) {p : ℝ} (hp : 0 ≤ p) : 0 < upto i n d p := by
  rw [upto_eq _ _ _ hp]
  exact (low_pos ..).trans_le (low_extensions ..)

private theorem upto_double {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : log 2 + log u ≤ log v) : 2*u ≤ v := by
  rw [←log_mul (by norm_num) hu.ne'] at h
  exact (log_le_log_iff (by positivity) hv).mp h

theorem uniform_band {δ ε : ℝ} (hδ : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ p : ℝ, 0 ≤ p → p ≤ Density.μ → ∀ i d : ℕ, d < 2^i →
      (2:ℝ)^n * Real.exp ((n:ℝ)*(envelope p - ε)) ≤
        Density.mass (2^n) (fun x => (p-δ)*n < (count i n d x:ℝ) ∧ (count i n d x:ℝ) ≤ p*n) := by
  obtain ⟨C,hC,h⟩ := conditional_cdf
  obtain ⟨c,hc,hg⟩ := envelope_gain hδ
  have ht := log_error_limit (exp (2*C+log 2)) 26
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds (lt_min he hc))]
    with n hn hs p hp hq i d hd
  rw [log_exp,div_lt_iff₀ (by positivity)] at hs
  have hn' : 0 < (2:ℝ)^n := by positivity
  have hu (q : ℝ) (hh : 0 ≤ q) :
      |log (upto i n d q) - log (2^n) - n*envelope q| ≤ C + 13*log (n+1:ℝ) := by
    rw [←log_div (upto_pos i n d hh).ne' hn'.ne',upto_eq _ _ _ hh]
    exact h i n d hd hn q hh
  have hh := (abs_le.mp (hu p hp)).1
  have h₁ : 2*(2^n * exp ((n:ℝ)*(envelope p-ε))) ≤ upto i n d p := by
    apply upto_double (by positivity) (upto_pos i n d hp)
    rw [log_mul hn'.ne' (exp_pos _).ne',log_exp]
    linarith only [hh,hs,hC,log_nonneg (by simp : (1:ℝ) ≤ n+1),mul_le_mul_of_nonneg_right
      (min_le_left ε c) (Nat.cast_nonneg (α:=ℝ) n)]
  rcases lt_or_ge p δ with hlt|hle
  · apply le_trans _ (mass_mono (P:=fun x => (count i n d x:ℝ) ≤ p*n) le_rfl ?_)
    · change _ ≤ upto i n d p
      linarith only [h₁,(upto_pos i n d hp)]
    intro x _ hx
    exact ⟨(mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (by positivity)).trans_le
      (Nat.cast_nonneg _),hx⟩
  have hz := sub_nonneg.mpr hle
  have h₂ : 2*upto i n d (p-δ) ≤ upto i n d p := by
    apply upto_double (upto_pos i n d hz) (upto_pos i n d hp)
    linarith only [hh,hs,(abs_le.mp (hu _ hz)).2,mul_le_mul_of_nonneg_right
      ((min_le_right ε c).trans (hg p hle hq)) (Nat.cast_nonneg (α:=ℝ) n)]
  have h₃ : upto i n d p ≤ upto i n d (p-δ) +
      mass (2^n) (fun x => (p-δ)*n < (count i n d x:ℝ) ∧ (count i n d x:ℝ) ≤ p*n) := by
    apply le_trans _ (mass_or ..)
    exact mass_mono le_rfl (fun x _ hx => or_iff_not_imp_left.mpr fun hh => ⟨lt_of_not_ge hh,hx⟩)
  linarith only [h₁,h₂,h₃]

#print axioms uniform_band
end Bounds.BasinMean
