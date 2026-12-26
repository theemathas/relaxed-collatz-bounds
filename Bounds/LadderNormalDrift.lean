import Bounds.LadderNormal

/-!
# Average displacement from the deterministic log scale
-/

noncomputable section
namespace Bounds.Normal
open Real Finset Variable Plan Filter Clock Resample
open scoped Classical

variable {N R M d s : ℕ} {u t L : ℝ}

def baseline (N d : ℕ) := log N-lam*d

theorem base_pos (sz : Size N d) : 0 ≤ baseline N d := by
  unfold baseline
  have hh : lam ≤ 2 := by linarith only [lam_eq,log_nonneg (by norm_num : (1:ℝ)≤3),
    log2_bounds.2]
  linarith only [sz.lo,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg d),Nat.cast_nonneg (α:=ℝ) d]

theorem total_out (_hu : 0<u) (hu' : u ≤ ε)
    (hf : Full d u (1/(d:ℝ)^3)) :
    ∑ s ∈ times d, (if s∈good d u then 0 else prob d s) ≤ 1/(d:ℝ)^3 := by
  have hsub : good d u ⊆ times d := by
    intro s hs
    obtain ⟨h,h'⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨h,h'.trans (mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg d))⟩
  have hh : (∑ s ∈ times d, if s∈good d u then 0 else prob d s) +
      (∑ s ∈ good d u, prob d s) = ∑ s ∈ times d, prob d s := by
    have he : (∑ s ∈ times d, if s ∈ good d u then prob d s else 0) =
        ∑ s ∈ good d u, prob d s := by
      rw [←sum_filter]
      congr 1
      ext s
      exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hsub h,h⟩⟩
    rw [←he,←sum_add_distrib]
    exact sum_congr rfl fun s _ => by by_cases h : s∈good d u <;> simp [h]
  unfold Full at hf
  linarith only [hh,hf,total_le d]

theorem one (sz : Size N d) (hs : s ∈ times d)
    (hg : 2*(d:ℝ)^3 ≤ 2^d) :
    |log (nextN N d s)-baseline N d| ≤ |(s:ℝ)-2*d| + 1/(d:ℝ)^3 := by
  let M := nextN N d s
  have h := Clock.step sz (le_refl ε) hs rfl
  have hm := (Band.next h).large
  have hd : (0:ℝ)<d := by exact_mod_cast sz.hd
  have h₁ : (d:ℝ)^3 ≤ M := by
    have h₂ : (2:ℝ)^d ≤ M := by
      exact_mod_cast (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(150*d))).trans hm
    linarith only [h₂,hg,pow_nonneg hd.le 3]
  have h₂ := (logs sz hs rfl).2.1
  have h₃ := rounded h rfl
  have h₄ := one_div_le_one_div_of_le (pow_pos hd 3) h₁
  have h₅ : |((s:ℝ)-2*d)*log 2| ≤ |(s:ℝ)-2*d| := by
    rw [abs_mul,abs_of_nonneg (log_nonneg (by norm_num : (1:ℝ)≤2))]
    exact mul_le_of_le_one_right (abs_nonneg _) log2_bounds.2
  change |log M-baseline N d| ≤ _
  change log M ≤ _ at h₂
  change _ ≤ log M+1/M at h₃
  unfold baseline
  rw [lam_eq]
  apply abs_le.mpr
  have hh := abs_le.mp h₅
  constructor <;> linarith only [h₄,h₂,h₃,hh.1,hh.2,show 0 ≤ (1:ℝ)/d^3 by positivity]

theorem drift (hu : 0<u) :
    ∀ᶠ d : ℕ in atTop, ∀ N, Size N d →
      ∑ s ∈ times d, prob d s * |log (nextN N d s)-baseline N d| ≤ u*d := by
  let v := min (u/3) ε
  have hv : 0<v := lt_min (by positivity) ep
  filter_upwards [Resample.large 3,Resample.full 3 hv,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (10/u))]
    with d hg hf hd N sz
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast sz.hd
  have hd₂ := zero_lt_one.trans_le hd₁
  have h₁ : (1:ℝ)/d^3 ≤ u/10 := by
    apply (div_le_div_of_nonneg_left (by norm_num) hd₂
      (by linarith only [pow_le_pow_right₀ hd₁ (by decide : 1≤3),pow_one (d:ℝ)]
        : (d:ℝ) ≤ d^3)).trans
    rw [div_le_div_iff₀ hd₂ (by norm_num)]
    linarith only [(div_le_iff₀ hu).mp hd]
  have h₂ := total_out hv (min_le_right ..) hf.1
  apply le_trans (b:=∑ s ∈ times d,
    (prob d s*(v*d+1/(d:ℝ)^3)+(if s∈good d v then 0 else prob d s)*(2*(d:ℝ))))
  · apply sum_le_sum
    intro s hs
    have hh := one sz hs hg
    have hp := prob_nn d s
    split
    next h =>
      rw [zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (hh.trans
        (add_le_add_left (mem_filter.mp h).2 _)) hp
    next =>
      have ht : (s:ℝ) < 3*d := by exact_mod_cast early hs
      have hw : |(s:ℝ)-2*d| ≤ 2*d := by
        apply abs_le.mpr
        constructor <;> linarith only [ht,hd₁,Nat.cast_nonneg (α:=ℝ) s]
      rw [←mul_add]
      exact mul_le_mul_of_nonneg_left
        (by linarith only [hh,hw,mul_nonneg hv.le hd₂.le]) hp
  rw [sum_add_distrib,←sum_mul,←sum_mul]
  have ha := mul_le_mul_of_nonneg_right (total_le d)
    (show 0 ≤ v*d+1/(d:ℝ)^3 by positivity)
  have hb := mul_le_mul_of_nonneg_right (h₂.trans h₁) (show 0 ≤ 2*(d:ℝ) by positivity)
  linarith only [ha,hb,h₁,mul_nonneg hu.le hd₂.le,mul_le_mul_of_nonneg_left hd₁ hu.le,
    mul_le_mul_of_nonneg_right (show v ≤ u/3 from min_le_left ..) hd₂.le]

end Bounds.Normal
