import Bounds.LadderTaoWeight
import Bounds.LadderTaoRange
import Bounds.LadderTaoTail

/-!
# Large initial four-adic valuation

Drop the common factor 4^d and mix over the number of ones in those
d pairs. For typical counts the loss of precision is bounded by a
constant factor. In the exceptional tail an exponential bound absorbs
the polynomial loss.
-/

noncomputable section
namespace Bounds.Tao
open Filter

variable {F : ℕ → ℤ → ℝ} {A R r d i T : ℕ} {C : ℝ} {u : ℤ}

private theorem typical (h : Envelope F) (hm : Maximum F A R C)
    (hr : r ≤ R) (hd : 100*T+1 ≤ d)
    (hk : 2*|4^d*u| ≤ 3^r) (hu : ¬ 3 ∣ u) (hi : 6*i ≤ 7*d) :
    F (r-i) u ≤ C/W A r*30^A * march (mask u r) T 0 0 i := by
  have hp := remove_precision hk hu
  apply h.compare (by omega) (by omega) hu (by simp)
    (remaining hk hp hd hi)
  apply hm.cap hr (Nat.sub_le ..)
  intro b hb hb'
  have : r+1 ≤ 30*(b+1) := by omega
  exact_mod_cast this

private theorem atypical (hm : Maximum F A R C) (hr : r ≤ R)
    (hd : 1 ≤ d) (hu : ¬ 3 ∣ u) (hi : 7*d ≤ 6*i) (hi' : i ≤ 2*d) :
    F (r-i) u ≤ C/W A r * levy A d i := by
  have ht := hm.cap (p:=0) hr (Nat.sub_le r i) (x:=3*d)
    (fun b _ hb => by
      have h₁ : r+1 ≤ b+3*d := by omega
      have h₂ : b ≤ 3*d*b := Nat.le_mul_of_pos_left _ (by omega)
      have h₃ : r+1 ≤ 3*d*(b+1) := by rw [Nat.mul_succ]; omega
      exact_mod_cast h₃)
  apply (ht _ _ le_rfl (by omega) hu).trans
  exact mul_le_mul_of_nonneg_left (levy_large A hi)
    (div_nonneg hm.1 (W_pos ..).le)

theorem long (A : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ {F : ℕ → ℤ → ℝ} {R r C u},
      Envelope F → Maximum F A R C → r ≤ R →
      ¬ 3 ∣ u → ¬ 4 ∣ u → 2*|4^d*u| ≤ 3^r →
      W A r * F r (4^d*u) ≤ (1/2)*C := by
  obtain ⟨T,hT⟩ := Pulses.small (show 0 < 1/(4*(30:ℝ)^A) by positivity)
  filter_upwards [hT,levy_small A (show 0 < (1:ℝ)/4 by norm_num),
    eventually_ge_atTop (100*T+1)] with d h₁ h₂ hd
  intro F R r C u h hm hr hu hf hk
  let w := mask u r
  have hw := mask_pulses hf r
  let G := march w T 0 0
  let q := C/W A r
  have hq : 0 ≤ q := div_nonneg hm.1 (W_pos ..).le
  have hg : F r (4^d*u) ≤ mix (2*d) (fun i => q*30^A*G i + q*levy A d i) 0 := by
    apply (h.unroll r d u).trans
    apply mix_mono
    intro i _ hi
    rcases le_total (6*i) (7*d) with h₀|h₀
    · exact (typical h hm hr hd hk hu h₀).trans
        (le_add_of_nonneg_right (mul_nonneg hq (levy_pos ..)))
    exact (atypical hm hr (by omega) hu h₀ (by omega)).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (hw.bound _ _ _ i).1))
  rw [mix_add,mix_mul,mix_mul] at hg
  have he : q*30^A*mix (2*d) G 0 ≤ q/4 := by
    apply (mul_le_mul_of_nonneg_left (h₁ w hw) (by positivity : 0 ≤ q*30^A)).trans
    exact le_of_eq (by field_simp)
  have hf : F r (4^d*u) ≤ q/2 := by
    linarith only [he,hg,mul_le_mul_of_nonneg_left h₂ hq]
  apply (mul_le_mul_of_nonneg_left hf (W_pos ..).le).trans
  unfold q
  rw [←mul_div_assoc,mul_div_cancel₀ _ (W_pos ..).ne']
  exact le_of_eq (by ring)

end Bounds.Tao
