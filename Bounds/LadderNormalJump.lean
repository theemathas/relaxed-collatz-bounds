import Bounds.LadderNormalModel

/-!
# The Gaussian comparison on a single step

For every target accuracy η, the loss at each step is bounded by an
inverse cube and a small multiple of the drop in log scale.
-/

noncomputable section
namespace Bounds.Normal
open Real Finset Variable Plan Filter Clock Resample
open scoped Classical

variable {N R d : ℕ} {η t H : ℝ}

def Geometric : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ v : ℝ, |v|≤1 →
    ‖factor d v-(exp (-(v^2)*d):ℂ)‖ ≤ 10*d * |v|^3+1/(d:ℝ)^5

theorem near (g : Geometric) (hη : 0<η) :
    ∀ᶠ d : ℕ in atTop, ∀ N, Size N d → ∀ t : ℝ,
      |t| ≤ 1/31 → |t| ≤ η/10^12 →
      ‖carrier N d t*factor d (t*r)-model (log N) t‖ ≤
        (η/1000)*d*t^2+1/(d:ℝ)^3 := by
  filter_upwards [g] with d hg N sz t ht ht'
  have hd : (1:ℝ)≤d := by exact_mod_cast sz.hd
  have hp := zero_lt_one.trans_le hd
  have hh : |t*r| ≤ |t| * 31 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left r_small (abs_nonneg _)
  have hv : |t*r| ≤ 1 := by linarith only [hh,ht]
  rw [←identity N d t,←mul_sub,norm_mul]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (carrier_bound sz t))
  apply (hg _ hv).trans
  apply add_le_add
  · have hc : |t*r|^3 ≤ (|t| * 31)^3 := pow_le_pow_left₀ (abs_nonneg _) hh 3
    rw [mul_pow,pow_succ (|t|) 2,sq_abs] at hc
    linarith only [mul_le_mul_of_nonneg_left hc hp.le,
      mul_le_mul_of_nonneg_left ht' (mul_nonneg hp.le (sq_nonneg t)),
      mul_nonneg (mul_nonneg hη.le hp.le) (sq_nonneg t)]
  exact one_div_le_one_div_of_le (pow_pos hp 3) (pow_le_pow_right₀ hd (by decide))

theorem jump (g : Geometric) (hr : 1≤R) (hη : 0<η) :
    ∀ᶠ d : ℕ in atTop, ∀ N, Size N d →
      ∀ t : ℝ, |t| ≤ 1/31 → |t| ≤ η/10^12 →
      ∀ H : ℝ, 0≤H →
      (∀ s ∈ times d, ‖odd (nextN N d s) R t-model (log (nextN N d s)) t‖ ≤ H) →
      ‖odd N R t-model (log N) t‖ ≤ H + (η/200)*d*t^2+10^6/(d:ℝ)^3 := by
  have hp := V_pos
  let u := η/(1000*V)
  have hu : 0<u := by unfold u; positivity
  filter_upwards [near g hη, Normal.step R hr, Resample.large 3, drift hu]
    with d hg hs hl hm N sz t ht ht' H h₀ hv
  have h₁ := hs N sz t
  have h₂ := transfer sz hl (by linarith only [ht]) h₀ hv (hm N sz)
  have h₃ := hg N sz t ht ht'
  have h₄ : V*t^2*(u*d) = η/1000*d*t^2 := by unfold u; field_simp
  rw [h₄] at h₂
  rw [←dist_eq_norm] at h₁ h₂ h₃ ⊢
  apply le_trans (dist_triangle _ (transform N R d t) _)
  apply le_trans (add_le_add h₁ ((dist_triangle _ _ _).trans (add_le_add h₂ h₃)))
  simp only [div_eq_mul_inv]
  linarith only [show 0 ≤ ((d:ℝ)^3)⁻¹ by positivity,
    show 0 ≤ η*(d:ℝ)*t^2 by positivity]

end Bounds.Normal
