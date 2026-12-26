import Bounds.ExtraFrame

/-! Extract a factor of order 1/q from a single sufficiently
long common divisor, ignoring an exponentially small binomial tail. -/
noncomputable section
namespace Bounds.Tao
open Filter

variable {E q n d s r i T : ℕ} {u : ℤ} {F : ℕ → ℤ → ℝ}

/-- All primitive frequencies of precision at least s. -/
def Band (F : ℕ → ℤ → ℝ) (s : ℕ) (H : ℝ) : Prop :=
  ∀ r, s ≤ r → ∀ k, ¬3 ∣ k → F r k ≤ H

def targetMass (q n : ℕ) := ((2:ℝ)/q)^n

theorem targetMass_pos (hq : 0 < q) (n : ℕ) : 0 < targetMass q n := by
  unfold targetMass
  positivity

theorem atypical_cost (h : Loose E F) (hq : 0 < q) (hd : q ≤ d) (hi : 7*d ≤ 6*i)
    (r n : ℕ) (u : ℤ) :
    F (r-i) u ≤ targetMass q n / q * levy (n+1) d i := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hl : (q:ℝ) ≤ (3:ℝ)*d := by
    exact_mod_cast (show q ≤ 3*d by omega)
  have hr := (pow_le_pow_left₀ hp.le hl (n+1)).trans (levy_large (n+1) hi)
  apply (h.range ..).2.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hr (div_nonneg (targetMass_pos hq _).le hp.le))
  rw [targetMass,div_pow,pow_succ]
  field_simp
  exact one_le_pow₀ (by norm_num)

theorem long_cost (h : Loose E F) (hs : E ≤ s) (hr : 40*s ≤ r)
    (hu : ¬3 ∣ u) (hf : ¬4 ∣ u) (hk : 2*|4^d*u| ≤ 3^r)
    (hq : 0 < q) (hd : q ≤ d) (ht : 100*T+1 ≤ d)
    (hh : Band F s (targetMass q n))
    (hm : mix (2*d) (march (mask u r) T 0 0) 0 ≤ 1/(q:ℝ))
    (hl : mix (2*d) (levy (n+1) d) 0 ≤ 1) :
    F r (4^d*u) ≤ targetMass q (n+1) := by
  let w := mask u r
  let G := march w T 0 0
  have hw := mask_pulses hf r
  have hp := remove_precision hk hu
  have h₀ := (targetMass_pos hq n).le
  have h₁ : 0 ≤ targetMass q n / q := by positivity
  have hg : F r (4^d*u) ≤ mix (2*d)
      (fun i => targetMass q n * G i + targetMass q n / q * levy (n+1) d i) 0 := by
    apply (h.unroll r d u).trans
    apply mix_mono
    intro i _ hi
    rcases le_total (6*i) (7*d) with hi'|hi'
    · have hb : s + 2*T ≤ r-i := by omega
      have hc : Cap F (r-i) (2*T) (targetMass q n) := fun b k _ hb' => hh b (by omega) k
      apply le_trans _ (le_add_of_nonneg_right (mul_nonneg h₁ (levy_pos ..)))
      exact h.compare (by omega) (by omega) hu (by simp) (remaining hk hp ht hi') hc
    exact (atypical_cost h hq hd hi' r n u).trans
      (le_add_of_nonneg_left (mul_nonneg h₀ (hw.bound ..).1))
  rw [mix_add,mix_mul,mix_mul] at hg
  apply hg.trans
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hm h₀) (mul_le_mul_of_nonneg_left hl h₁))
  unfold targetMass
  rw [pow_succ]
  exact le_of_eq (by ring)

end Bounds.Tao
