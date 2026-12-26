import Bounds.BasinPressureConditional
import Bounds.BasinPressureWitness

/-!
# A uniform lower bound on continuations in a slope interval

The exponent for a half-open interval ending at or below the mean
is the exponent of its right endpoint. The horizon threshold may
depend on the interval and the exponent loss, but is uniform over
all prefixes.
-/
noncomputable section
namespace Bounds.BasinMean
open Density Real Filter
open scoped Classical Topology

variable {p q a : ℝ}

theorem envelope_mix (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (1-a)*envelope p + a*envelope q ≤ envelope ((1-a)*p+a*q) := by
  letI : Nonempty (Set.Ici (0:ℝ)) := ⟨⟨0,show (0:ℝ) ≤ 0 from le_rfl⟩⟩
  apply le_ciInf
  intro θ
  have h₁ := mul_le_mul_of_nonneg_left (envelope_le hp θ.property) (sub_nonneg.mpr ha')
  have h₂ := mul_le_mul_of_nonneg_left (envelope_le hq θ.property) ha
  linarith only [h₁,h₂]

theorem envelope_strict (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ μ) :
    envelope p < envelope q := by
  have hm := hpq.trans_le hq
  let a := (q-p)/(μ-p)
  have ha : 0 < a := div_pos (sub_pos.mpr hpq) (sub_pos.mpr hm)
  have he : a*(μ-p) = q-p := div_mul_cancel₀ _ (sub_pos.mpr hm).ne'
  have ha' : a ≤ 1 := (div_le_one (sub_pos.mpr hm)).mpr (by linarith)
  have hh := envelope_mix hp μ_nonneg ha.le ha'
  rw [envelope_zero le_rfl,show (1-a)*p+a*μ=q by linarith only [he]] at hh
  linarith only [hh,mul_neg_of_pos_of_neg ha ((negative_iff hp).mpr hm)]

private theorem extensions_eq (i n d : ℕ) (hp : 0 ≤ p) :
    extensions i n d ⌊p*n⌋₊ = mass (2^n) (fun x => (count i n d x:ℝ) ≤ p*n) := by
  unfold extensions
  congr 1
  funext x
  rw [← Nat.le_floor_iff (by positivity)]
  unfold count
  exact propext (by omega)

private theorem split_extensions (i n d : ℕ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    extensions i n d ⌊q*n⌋₊ ≤ extensions i n d ⌊p*n⌋₊ +
      mass (2^n) (fun x => p*n < (count i n d x:ℝ) ∧ (count i n d x:ℝ) ≤ q*n) := by
  rw [extensions_eq _ _ _ hp,extensions_eq _ _ _ hq]
  apply le_trans _ (mass_or ..)
  exact mass_mono le_rfl (fun x _ hx => or_iff_not_imp_left.mpr fun hh => ⟨lt_of_not_ge hh,hx⟩)

private theorem double_of_log {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : log 2 + log u ≤ log v) : 2*u ≤ v := by
  rw [←log_mul (by norm_num) hu.ne'] at h
  exact (log_le_log_iff (by positivity) hv).mp h

theorem band {p q ε : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ Density.μ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ i d : ℕ, d < 2^i →
      (2:ℝ)^n * Real.exp ((n:ℝ)*(envelope q - ε)) ≤
      Density.mass (2^n) (fun x => p*n < (count i n d x:ℝ) ∧ (count i n d x:ℝ) ≤ q*n) := by
  obtain ⟨C,hC,h⟩ := conditional_cdf
  have hδ := sub_pos.mpr (envelope_strict hp hpq hq)
  have ht := log_error_limit (exp (2*C+log 2)) 26
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds (lt_min he hδ))]
    with n hn hs i d hd
  rw [log_exp,div_lt_iff₀ (by positivity)] at hs
  have hn' : 0 < (2:ℝ)^n := by positivity
  have hq' := hp.trans hpq.le
  have hp₀ := (low_pos ..).trans_le (low_extensions i n d ⌊p*n⌋₊)
  have hq₀ := (low_pos ..).trans_le (low_extensions i n d ⌊q*n⌋₊)
  have hp₁ := (abs_le.mp (h i n d hd hn p hp)).2
  have hq₁ := (abs_le.mp (h i n d hd hn q hq')).1
  rw [log_div hp₀.ne' hn'.ne'] at hp₁
  rw [log_div hq₀.ne' hn'.ne'] at hq₁
  have h₁ : 2*extensions i n d ⌊p*n⌋₊ ≤ extensions i n d ⌊q*n⌋₊ := by
    apply double_of_log hp₀ hq₀
    linarith only [hp₁,hq₁,hs,mul_le_mul_of_nonneg_right
      (min_le_right ε (envelope q-envelope p)) (Nat.cast_nonneg (α:=ℝ) n)]
  have h₂ : 2*(2^n * exp ((n:ℝ)*(envelope q-ε))) ≤ extensions i n d ⌊q*n⌋₊ := by
    apply double_of_log (by positivity) hq₀
    rw [log_mul hn'.ne' (exp_pos _).ne',log_exp]
    linarith only [hq₁,hs,hC,log_nonneg (by simp : (1:ℝ) ≤ n+1),mul_le_mul_of_nonneg_right
      (min_le_left ε (envelope q-envelope p)) (Nat.cast_nonneg (α:=ℝ) n)]
  linarith only [h₁,h₂,split_extensions i n d hp hq']

#print axioms band
end Bounds.BasinMean
