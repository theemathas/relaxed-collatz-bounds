import Bounds.LadderTaoMean

/-!
# Attenuation under phase changes on an arithmetic progression

When the observation at time j can be separated by a shift preserving
all earlier observations, averaging the last observation brings a
fixed saving. Combining this with binomial smoothing gives arbitrarily
small upper bounds at a sufficiently long constant horizon.
-/

noncomputable section
namespace Bounds.Tao
open Filter
open scoped Topology

abbrev Mask := ℕ → ℕ → ℕ → ℝ

def atten : ℝ := 9999/10000
def ρ : ℝ := (3+atten)/4

structure Pulses (w : Mask) : Prop where
  range : ∀ j z i, 0 ≤ w j z i ∧ w j z i ≤ 1
  shift : ∀ j, 2 ≤ j → ∃ h ≤ 4^j,
    (∀ k < j, ∀ z i, w k z (i+h) = w k z i) ∧
    (∀ z i, w j z i + w j z (i+h) ≤ 1+atten)

def march (w : Mask) : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, _, _, _ => 1
  | p+1, j, z, i =>
    (march w p (j+1) z i + 2*w j z i*march w p (j+1) (z+1) i +
       march w p (j+1) (z+2) i)/4

namespace Pulses
variable {w : Mask}

theorem bound (h : Pulses w) (p j z i : ℕ) :
    0 ≤ march w p j z i ∧ march w p j z i ≤ 1 := by
  induction p generalizing j z with
  | zero => rw [march]; norm_num
  | succ p ih =>
    rw [march]
    obtain ⟨a,A⟩ := ih (j+1) z
    obtain ⟨b,B⟩ := ih (j+1) (z+1)
    obtain ⟨c,C⟩ := ih (j+1) (z+2)
    obtain ⟨d,D⟩ := h.range j z i
    exact ⟨by positivity, by linarith only [A,C,mul_le_mul D B b zero_le_one]⟩

theorem pair (h : Pulses w) {k t : ℕ}
    (h₁ : ∀ a < k, ∀ z i, w a z (i+t) = w a z i)
    (h₂ : ∀ z i, w k z i + w k z (i+t) ≤ 1+atten)
    (p j z i : ℕ) (hj : j+p=k) :
    march w (p+1) j z i + march w (p+1) j z (i+t) ≤ 2*ρ * march w p j z i := by
  induction p generalizing j z with
  | zero =>
    rw [Nat.add_zero] at hj
    subst k
    simp only [march]
    unfold ρ
    linarith only [h₂ z i]
  | succ p ih =>
    have he : j+1+p=k := by omega
    rw [march]
    have J : ∀ a z, march w (a+1) j z i =
      (march w a (j+1) z i + 2*w j z i*march w a (j+1) (z+1) i +
       march w a (j+1) (z+2) i)/4 := by intros; rw [march]
    nth_rw 1 [show march w (p+1+1) j z (i+t) = _ from march.eq_2 ..]
    rw [J p,h₁ _ (by omega)]
    linarith only [ih (j+1) z he,ih (j+1) (z+2) he,
      mul_le_mul_of_nonneg_left (ih (j+1) (z+1) he) (h.range j z i).1]

theorem small {η : ℝ} (hη : 0 < η) :
    ∃ T : ℕ, ∀ᶠ d : ℕ in atTop, ∀ w : Mask, Pulses w →
      mix (2*d) (march w T 0 0) 0 ≤ η := by
  have hr : 0 ≤ ρ := by norm_num [ρ,atten]
  have hr' : ρ < 1 := by norm_num [ρ,atten]
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').eventually
    (gt_mem_nhds (show 0 < η/2 by positivity))).exists
  let δ := η / (k+1:ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨k+2,?_⟩
  filter_upwards [mix_smooth (4^(k+2)) hd] with d hs
  intro w h
  let G (l : ℕ) := mix (2*d) (march w l 0 0) 0
  have step (l : ℕ) (hl : l ≤ k) : G (l+2) ≤ ρ^l + l*δ/2 := by
    induction l with
    | zero =>
      simpa [G] using mix_bound (f:=march w 2 0 0) (c:=1)
        (fun i => (h.bound _ _ _ i).2) (2*d) 0
    | succ l ih =>
      obtain ⟨t,ht,h₁,h₂⟩ := h.shift (l+2) (by omega)
      have hh := hs (march w (l+2+1) 0 0) (h.bound _ _ _) t
        (ht.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      have he : mix (2*d) (fun i => march w (l+2+1) 0 0 i +
          march w (l+2+1) 0 0 (i+t)) 0 ≤
          mix (2*d) (fun i => 2*ρ*march w (l+2) 0 0 i) 0 :=
        mix_mono fun i _ _ => h.pair h₁ h₂ _ _ _ _ (by omega)
      rw [mix_add,mix_shift,Nat.zero_add,mix_mul] at he
      unfold G at *
      rw [Nat.cast_succ,pow_succ]
      linarith only [hh,he,mul_le_mul_of_nonneg_left (ih (by omega)) hr,
        mul_le_mul_of_nonneg_right hr'.le
          (mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) hd.le)]
  have hδ : ((k:ℝ)+1)*δ = η := mul_div_cancel₀ _ (by positivity)
  change G (k+2) ≤ η
  linarith only [step k le_rfl,hk,hd,hδ]

end Pulses
end Bounds.Tao
