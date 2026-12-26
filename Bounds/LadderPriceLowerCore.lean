import Bounds.PriceMean
import Bounds.SpeedTest
import Bounds.DensityLower

/-!
# Rare weighted prefixes

Reduce the mass of a union of weighted crossings to the exponential
lower tail at a single halving count. No information on the distribution
of the integer chosen by an optimal continuation is assumed.
-/

noncomputable section
namespace Bounds.Price
open Density Real Finset Filter
open Speed (ind mass_two)
open scoped Classical

def Fits (r C : ℝ) (x : ℕ) : Prop :=
  ∃ a b e, Trace x a b 1 e ∧ (a:ℝ)+b+r*e ≤ C*log x

def Fast (r C : ℝ) (x : ℕ) : Prop :=
  ∃ a b e, Trace x a b 1 e ∧ (a:ℝ)+b+r*e < C*log x

def Cut (t p : ℝ) (h x : ℕ) : Prop :=
  ∃ b ≤ h, drift p*h ≤ b*log 2 ∧ A t b x ≤ p*b

/-- Large-box lower tail at a fixed count. -/
def Tail (t p : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ b : ℕ in atTop, ∀ᶠ D : ℕ in atTop,
    mass (2^D) (fun x => A t b x ≤ p*b) ≤ (2:ℝ)^D * exp (-c*b)

variable {t p : ℝ}

theorem Tail.interval (hu : Tail t p) (ht : 0 ≤ t) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b : ℕ in atTop, ∀ M : ℕ,
      mass M (fun x => A t b x ≤ p*b) ≤ ((M:ℝ)+2^b)*exp (-c*b) := by
  obtain ⟨c,hc,h⟩ := hu
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with b hb M
  obtain ⟨D,hD,hd⟩ := (hb.and (eventually_ge_atTop b)).exists
  let P := fun x => A t b x ≤ p*b
  have hf : ∀ x, ind P (x%2^b) = ind P x := by
    intro x
    simp [ind,P,A_mod t ht]
  have hmean : avg b (ind P) ≤ exp (-c*b) := by
    rw [mass_two] at hD
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [avg_large z _ hf] at hD
    exact le_of_mul_le_mul_left hD (by positivity)
  have hs (u : ℕ) : mass (2^b) (fun j => P (u+j)) ≤
      ((2^b:ℕ):ℝ)*exp (-c*b) := by
    rw [mass_two,Nat.cast_pow,Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [one_mul] using ((avg_odd (ind P) hf u 1 (by decide)).le.trans hmean)
  simpa using mass_complete (N:=M) (by positivity : 0 < 2^b) (exp_pos (-c*b)).le hs

theorem Tail.cuts (hu : Tail t p) (ht : 0 ≤ t) (hd : 0 < drift p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℕ in atTop, ∀ M : ℕ,
      mass M (Cut t p h) ≤ ((M:ℝ)+2^h)*exp (-c*h) := by
  obtain ⟨c,hc,hfit⟩ := hu.interval ht
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.mp hfit
  let d := c*drift p/log 2
  have hd₀ : 0 < d := by unfold d; positivity
  refine ⟨d/2,by positivity,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hd).eventually
    (eventually_ge_atTop (b₀*log 2)),eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually
    (poly_exp 1 (by norm_num : (0:ℝ)<2) (by positivity : 0 < d/2))] with h h₀ hh hpoly M
  let Q := fun (b x : ℕ) => b ≤ h ∧ drift p*h ≤ (b:ℝ)*log 2 ∧ A t b x ≤ p*b
  have hQ (b : ℕ) (hb : b < h+1) :
      mass M (Q b) ≤ ((M:ℝ)+2^h)*exp (-d*h) := by
    by_cases hl : drift p*h ≤ b*log 2
    · have hb₁ : b₀ ≤ b := Nat.cast_le (α := ℝ) |>.mp
        (le_of_mul_le_mul_right (h₀.trans hl) h2)
      apply (mass_mono le_rfl (Q:=fun x => A t b x ≤ p*b) (fun _ _ q => q.2.2)).trans
      apply (hb₀ b hb₁ M).trans
      refine mul_le_mul (add_le_add_right (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ hb)) _)
        (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
      unfold d
      field_simp
      linarith only [hl]
    rw [mass_zero (fun _ _ q => hl q.2.1)]
    positivity
  apply (mass_bind Q ?_ hQ).trans
  · have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
    rw [pow_one] at hpoly
    have hc' : ((h+1:ℕ):ℝ) ≤ exp (d/2*h) := by push_cast; linarith
    apply (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ ((M:ℝ)+2^h)*exp (-d*h))).trans
    rw [mul_left_comm,← exp_add,show d/2*h+-d*h=-(d/2)*h by ring]
  rintro x _ ⟨b,hb,h₁,h₂⟩
  exact ⟨b,by omega,hb,h₁,h₂⟩

end Bounds.Price
