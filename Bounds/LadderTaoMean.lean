import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smoothing by the number of ones in independent bits

Translation by any fixed number of places has vanishing cost. We
give a variance proof that avoids local limit estimates.
-/

noncomputable section
namespace Bounds.Tao
open Filter

def mix : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, i => f i
  | n+1, f, i => (mix n f i + mix n f (i+1))/2

variable {g f : ℕ → ℝ} {n i : ℕ}

theorem mix_pair (d : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    mix (2*(d+1)) f i =
      (mix (2*d) f i + 2 * mix (2*d) f (i+1) + mix (2*d) f (i+2))/4 := by
  rw [Nat.mul_succ,mix,mix,mix]
  ring

theorem mix_const (c : ℝ) (n i : ℕ) : mix n (fun _ => c) i = c := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [mix,ih,ih]; ring

theorem mix_add (n : ℕ) (f g : ℕ → ℝ) (i : ℕ) :
    mix n (fun j => f j + g j) i = mix n f i + mix n g i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [mix,mix,mix,ih,ih]; ring

theorem mix_mul (n : ℕ) (c : ℝ) (f : ℕ → ℝ) (i : ℕ) :
    mix n (fun j => c*f j) i = c*mix n f i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [mix,mix,ih,ih]; ring

theorem mix_shift (n : ℕ) (f : ℕ → ℝ) (h i : ℕ) :
    mix n (fun j => f (j+h)) i = mix n f (i+h) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [mix,mix,ih,ih,Nat.add_right_comm i 1 h]

theorem mix_mono (h : ∀ j, i ≤ j → j ≤ i+n → f j ≤ g j) : mix n f i ≤ mix n g i := by
  induction n generalizing i with
  | zero => exact h i le_rfl le_rfl
  | succ n ih =>
    rw [mix,mix]
    exact div_le_div_of_nonneg_right
      (add_le_add (ih fun j hj hk => h j hj (by omega))
        (ih fun j hj hk => h j (by omega) (by omega))) (by norm_num)

theorem mix_bound {c : ℝ} (h : ∀ j, f j ≤ c) (n i : ℕ) : mix n f i ≤ c := by
  exact (mix_mono (g:=fun _ => c) fun j _ _ => h j).trans (mix_const c n i).le

theorem mix_pow (a : ℝ) (n i : ℕ) :
    mix n (fun j => a^j) i = a^i*((1+a)/2)^n := by
  induction n generalizing i with
  | zero => simp [mix]
  | succ n ih => rw [mix,ih,ih,pow_succ,pow_succ]; ring

private theorem M (n : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    mix (n+1) f i = (mix n f i+mix n f (i+1))/2 := by rw [mix]

private theorem variance (n : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    (n+1:ℝ)*(mix n f i-mix n f (i+1))^2 ≤
    4*(mix (n+1) (fun j => (f j)^2) i-(mix (n+1) f i)^2) := by
  induction n generalizing i with
  | zero => simp only [mix,Nat.cast_zero]; exact le_of_eq (by ring)
  | succ n ih =>
    rw [M (n+1),M (n+1),Nat.cast_succ]
    have h₁ := ih i
    have h₂ := ih (i+1)
    simp only [M n f] at h₁ h₂ ⊢
    linarith only [h₁,h₂,mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)
      (sq_nonneg (mix n f i-2*mix n f (i+1)+mix n f (i+2)))]

theorem mix_smooth (K : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j ∧ f j ≤ 1) →
      ∀ h ≤ K, mix (2*d) f 0 ≤ mix (2*d) f h + ε := by
  let δ := ε / ((K:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (4/δ^2)
  filter_upwards [eventually_ge_atTop m] with d hdm
  intro f hf
  have one (i : ℕ) : mix (2*d) f i ≤ mix (2*d) f (i+1)+δ := by
    by_contra! h
    have hb : 4 < ((↑(2*d:ℕ):ℝ)+1)*δ^2 := by
      have hm' := (div_lt_iff₀ (sq_pos_of_pos hd)).mp hm
      exact hm'.trans_le (mul_le_mul_of_nonneg_right (by
        push_cast; linarith only [Nat.cast_le (α:=ℝ) |>.mpr hdm,Nat.cast_nonneg (α:=ℝ) d])
        (sq_nonneg _))
    have h₁ : δ^2 ≤ (mix (2*d) f i - mix (2*d) f (i+1))^2 :=
      pow_le_pow_left₀ hd.le (by linarith only [h]) _
    have h₂ := (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (↑(2*d:ℕ):ℝ)+1)).trans
      (variance (2*d) f i)
    have h₃ : mix (2*d+1) (fun j => f j ^ 2) i ≤ 1 :=
      mix_bound (fun j => by simpa using pow_le_pow_left₀ (hf j).1 (hf j).2 2) _ _
    linarith only [h₂,h₃,hb,sq_nonneg (mix (2*d+1) f i)]
  have many (i : ℕ) : mix (2*d) f 0 ≤ mix (2*d) f i + i*δ := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith only [ih,one i]
  intro h hh
  have h₄ : ((K:ℝ)+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [many h,h₄,hd,
    mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hh) hd.le]

end Bounds.Tao
