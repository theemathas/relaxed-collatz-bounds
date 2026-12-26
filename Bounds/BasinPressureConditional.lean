import Bounds.BasinPressureSharp

/-! The same lower-tail law holds after specifying any low-bit prefix. -/
noncomputable section
namespace Bounds.BasinMean
open Density Real Finset Rejoin RelaxedCollatz
open scoped Classical

def extensions (i n d t : ℕ) := mass (2^n)
  (fun x => best (i+n) (d+2^i*x) ≤ best i d+t)

theorem low_extensions (i n d t : ℕ) : low n t ≤ extensions i n d t := by
  obtain ⟨y,hy⟩ := inherited i n d
  have ho : 3^(best i d)%2 ≠ 0 := by rw [three_pow_odd];decide
  let P := fun x => best n (y+3^(best i d)*x) ≤ t
  have h : low n t = mass (2^n) P := by
    have h₁ := sum_odd (b:=n) (fun x => if best n x ≤ t then (1:ℝ) else 0)
      (fun x => by simp only [best_mod]) y _ ho
    rw [low,mass_eq,mass_eq]
    apply Eq.trans _ (Eq.trans h₁.symm _)
    · exact sum_congr rfl (fun x _ => by by_cases h : best n x ≤ t <;> simp [h])
    exact sum_congr rfl (fun x _ => by
      by_cases h : best n (y+3^(best i d)*x) ≤ t <;> simp [P,h])
  rw [h]
  exact mass_mono le_rfl (fun x _ hx => (count_add i n d x).symm.le.trans
    (Nat.add_le_add_left ((hy x).trans hx) _))

theorem conditional_cdf :
    ∃ C : ℝ, 0 < C ∧ ∀ i n d : ℕ, d < 2^i → 0 < n → ∀ p : ℝ, 0 ≤ p →
      |log (extensions i n d ⌊p*n⌋₊ / (2:ℝ)^n) - n*envelope p| ≤ C+13*log (n+1:ℝ) := by
  obtain ⟨C,hC,h⟩ := sharp_cdf
  obtain ⟨K,hK,hd⟩ := polynomial
  refine ⟨C+log K,add_pos_of_pos_of_nonneg hC (log_nonneg hK),?_⟩
  intro i n d he hn p hp
  let t := ⌊p*n⌋₊
  have h₁ := low_extensions i n d t
  have h₂ : extensions i n d t ≤ K*(n+1:ℝ)^2 * low n t := hd i n d t he
  have h₃ := log_le_log (low_pos n t) h₁
  have h₄ := log_le_log ((low_pos n t).trans_le h₁) h₂
  have hk := zero_lt_one.trans_le hK
  rw [log_mul (by positivity) (low_pos ..).ne',log_mul hk.ne' (by positivity),log_pow] at h₄
  norm_num at h₄
  obtain ⟨hs,ht⟩ := h n hn p hp
  unfold logCDF at hs ht
  rw [log_div ((low_pos n t).trans_le h₁).ne' (by positivity),log_pow]
  exact abs_le.mpr ⟨by linarith only [h₃,ht,log_nonneg hK],
    by linarith only [h₄,hs,hC,log_nonneg (by simp : (1:ℝ) ≤ n+1)]⟩

#print axioms conditional_cdf
end Bounds.BasinMean
