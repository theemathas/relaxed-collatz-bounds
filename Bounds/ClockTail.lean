import Bounds.ScaleInput
import Bounds.DensityRare
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Concentration of the number of halvings before the next odd
state after d odd operations. We use the Pascal recursion for the
cumulative distribution, including the atom at d=s=0. -/

noncomputable section
namespace Bounds.Resample
open Real Finset Filter Tao
open scoped Classical

private def pt (d s : ℕ) : ℝ := (words s d).card / (2:ℝ)^s
private def cum (s d : ℕ) : ℝ := ∑ i ∈ range (s+1), pt d i

private theorem pt_nonneg (d s : ℕ) : 0 ≤ pt d s := by unfold pt; positivity

private theorem cum_nonneg (s d : ℕ) : 0 ≤ cum s d :=
  sum_nonneg (fun _ _ => pt_nonneg ..)

private theorem rec_pt (s d : ℕ) :
    pt (d+1) (s+1) = (pt (d+1) s + pt d s)/2 := by
  unfold pt
  rw [words_succ, card_union_of_disjoint (disjoint_succ s d),
    card_image_of_injOn (inj_succ s d), pow_succ, Nat.cast_add]
  ring

private theorem cum_zero (s : ℕ) : cum s 0 = 1 := by
  simp [cum,sum_range_succ',pt]

private theorem cum_initial (d : ℕ) : cum 0 (d+1) = 0 := by
  simp [cum,pt]

private theorem cum_add (s d : ℕ) : cum (s+1) d = cum s d + pt d (s+1) :=
  sum_range_succ (pt d) (s+1)

private theorem cum_rec (s d : ℕ) :
    cum (s+1) (d+1) = (cum s (d+1) + cum s d)/2 := by
  unfold cum
  rw [sum_range_succ']
  simp_rw [rec_pt,div_eq_mul_inv,←sum_mul,sum_add_distrib]
  simp [pt]

private theorem cum_le (s d : ℕ) : cum s d ≤ 1 := by
  induction s generalizing d with
  | zero => cases d <;> simp [cum_zero,cum_initial]
  | succ s ih =>
    cases d with
    | zero => simp [cum_zero]
    | succ d => rw [cum_rec]; linarith [ih d, ih (d+1)]

private theorem split_exp (s d : ℕ) (t : ℝ) :
    (exp (t*(s-2*(d+1:ℝ))+t^2/2*s) + exp (t*(s-2*(d:ℝ))+t^2/2*s))/2 ≤
    exp (t*((s+1:ℝ)-2*(d+1:ℝ))+t^2/2*(s+1:ℝ)) := by
  let a := t*((s+1:ℝ)-2*(d+1:ℝ))+t^2/2*s
  rw [show t*(s-2*(d+1:ℝ))+t^2/2*s = a + -t by unfold a; ring,
      show t*(s-2*(d:ℝ))+t^2/2*s = a + t by unfold a; ring,
      show t*((s+1:ℝ)-2*(d+1:ℝ))+t^2/2*(s+1:ℝ) = a + t^2/2 by unfold a; ring,
      exp_add a _,exp_add a _,exp_add a _]
  have h := mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq t) (exp_pos a).le
  rw [cosh_eq] at h
  linarith

private theorem chernoff (s d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    cum s d ≤ exp (t*(s-2*(d:ℝ))+t^2/2*s) ∧
    1-cum s d ≤ exp (-t*(s-2*(d:ℝ))+t^2/2*s) := by
  induction s generalizing d with
  | zero =>
    cases d with
    | zero => simp [cum_zero]
    | succ d =>
      rw [cum_initial]
      exact ⟨(exp_pos _).le,by rw [sub_zero,Nat.cast_zero,zero_sub,neg_mul_neg]; apply one_le_exp; positivity⟩
  | succ s ih =>
    cases d with
    | zero =>
      rw [cum_zero]
      exact ⟨by simp only [Nat.cast_zero,mul_zero,sub_zero]; apply one_le_exp; positivity,
        by simpa using (exp_pos _).le⟩
    | succ d =>
      rw [cum_rec]
      have h₁ := ih (d+1)
      push_cast at h₁ ⊢
      constructor
      · exact le_trans (by linarith [(ih d).1, h₁.1]) (split_exp s d t)
      have h := split_exp s d (-t)
      rw [neg_sq] at h
      exact le_trans (by linarith [(ih d).2, h₁.2]) h

theorem clock_upper (d : ℕ) (ε : ℝ) :
    (∑ s ∈ good d ε, (words s d).card / (2:ℝ)^s) ≤ 1 := by
  refine le_trans ?_ (cum_le (3*d) d)
  exact sum_le_sum_of_subset_of_nonneg
    ((filter_subset _ _).trans (range_mono (Nat.le_succ _))) (fun i _ _ => pt_nonneg d i)

private theorem right_cum {t : ℝ} {s d : ℕ} (ht : 0 < t)
    (hs : s ≤ 3*d) (hl : 2*d + 3*t*d ≤ (s:ℝ)) :
    1-cum s d ≤ exp (-(t^2)*d) := by
  apply (chernoff s d ht.le).2.trans
  rw [exp_le_exp]
  have hs' : (s:ℝ) ≤ 3*d := by exact_mod_cast hs
  linarith only [mul_le_mul_of_nonneg_left hs' (sq_nonneg t),
    mul_le_mul_of_nonneg_left hl ht.le,
    show (0:ℝ) ≤ t^2*d by positivity]

private theorem outside {t ε : ℝ} {d s : ℕ} (ht : 0 < t)
    (h₁ : 6*t ≤ 1) (h₂ : 6*t ≤ ε) (hd : 1 ≤ t*d)
    (hs : s ∈ range (3*d+1)) (h : s ∉ good d ε) :
    pt d s ≤ exp (-(t^2)*d) := by
  have hs' := mem_range.mp hs
  have hsd : (s:ℝ) ≤ 3*d := by exact_mod_cast (show s ≤ 3*d by omega)
  by_cases hl : 2*d + 6*t*d ≤ (s:ℝ)
  · have hsp : 0 < (s:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) d]
    cases s with
    | zero => simp at hsp
    | succ s =>
      push_cast at hl
      refine le_trans ?_ (right_cum (s:=s) ht (by omega) (by linarith))
      have hh := cum_le (s+1) d
      rw [cum_add] at hh
      linarith
  have hu : (s:ℝ) ≤ 2*d-6*t*d := by
    by_contra! hn
    have hlt : (s:ℝ) < 3*d := by
      linarith only [hl,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) d)]
    apply h
    refine mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast hlt),abs_le.mpr ?_⟩
    constructor <;> linarith only [hn,hl,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) d)]
  have him : pt d s ≤ cum s d :=
    single_le_sum (f:=pt d) (fun _ _ => pt_nonneg ..) (self_mem_range_succ s)
  apply (him.trans (chernoff s d ht.le).1).trans
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hsd (sq_nonneg t),
    mul_le_mul_of_nonneg_left hu ht.le,
    show (0:ℝ) ≤ t^2*d by positivity]

theorem clock_tail (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, 1-(d:ℝ)^(-(A:ℤ)) ≤
      ∑ s ∈ good d ε, (words s d).card / (2:ℝ)^s := by
  let t := min 1 ε / 6
  have ht : 0 < t := by unfold t; positivity
  have h₁ : 6*t ≤ 1 := by unfold t; linarith [min_le_left (1:ℝ) ε]
  have h₂ : 6*t ≤ ε := by unfold t; linarith [min_le_right (1:ℝ) ε]
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop 1,
    (hn.const_mul_atTop ht).eventually (eventually_ge_atTop 1),
    hn.eventually (Density.poly_exp (A+1) (by norm_num : (0:ℝ)<5)
      (by positivity : 0 < t^2))] with d hd htd he
  have hi : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hsub : good d ε ⊆ range (3*d+1) :=
    (filter_subset _ _).trans (range_mono (Nat.le_succ _))
  have hu : (∑ s ∈ range (3*d+1) \ good d ε, pt d s) ≤
      (3*d+1:ℝ) * exp (-(t^2)*d) := by
    calc
      _ ≤ ∑ _s ∈ range (3*d+1) \ good d ε, exp (-(t^2)*d) :=
        sum_le_sum fun _ hs => outside ht h₁ h₂ htd (mem_sdiff.mp hs).1 (mem_sdiff.mp hs).2
      _ ≤ ∑ _s ∈ range (3*d+1), exp (-(t^2)*d) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => (exp_pos _).le
      _ = _ := by simp
  have hr := right_cum (s:=3*d) (d:=d) ht le_rfl (by
    push_cast
    linarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) d)])
  rw [cum,←sum_sdiff hsub] at hr
  have hm : (3*d+2:ℝ)*exp (-(t^2)*d) ≤ (d:ℝ)^(-(A:ℤ)) := by
    rw [neg_mul, exp_neg, zpow_neg, zpow_natCast]
    change 5*(d:ℝ)^(A+1) ≤ exp (t^2*d) at he
    rw [pow_succ,mul_comm (t^2)] at he
    have hp : 0 < (d:ℝ) := by linarith
    field_simp
    linarith only [he,mul_le_mul_of_nonneg_left hi (pow_nonneg hp.le A)]
  change _ ≤ ∑ s ∈ good d ε, pt d s
  linarith only [hu,hr,hm]

#print axioms clock_tail
#print axioms clock_upper

end Bounds.Resample
