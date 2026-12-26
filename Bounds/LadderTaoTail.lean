import Bounds.LadderTaoMean

/-!
# Removing high-count prefixes
-/

noncomputable section
namespace Bounds.Tao
open Filter
open scoped Topology

def ξ : ℝ := 101/100

theorem ξ_pos : 0 < ξ := by norm_num [ξ]

def levy (A d i : ℕ) : ℝ := (((3:ℝ)*d)^A / (ξ^7)^d) * (ξ^6)^i

theorem levy_pos (A d i : ℕ) : 0 ≤ levy A d i := by
  have := ξ_pos
  unfold levy
  positivity

theorem levy_large (A : ℕ) {d i : ℕ} (hi : 7*d ≤ 6*i) :
    ((3:ℝ)*d)^A ≤ levy A d i := by
  have h₁ := ξ_pos
  unfold levy
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←pow_mul,←pow_mul]
  exact pow_le_pow_right₀ (by norm_num [ξ]) hi

theorem levy_small (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, mix (2*d) (levy A d) 0 ≤ ε := by
  let q := ((1+ξ^6)/2)^2 / ξ^7
  have hq : 0 ≤ q := by norm_num [q,ξ]
  have hq' : q < 1 := by norm_num [q,ξ]
  have h₀ := (tendsto_pow_const_mul_const_pow_of_lt_one A hq hq').const_mul ((3:ℝ)^A)
  rw [mul_zero] at h₀
  filter_upwards [h₀.eventually (gt_mem_nhds hε)] with d hd
  change mix (2*d) (fun i => levy A d i) 0 ≤ ε
  unfold levy
  rw [mix_mul,mix_pow,pow_zero,one_mul,pow_mul,mul_pow]
  apply le_trans _ hd.le
  unfold q
  rw [div_pow _ (ξ^7) d]
  exact le_of_eq (by ring)

end Bounds.Tao
