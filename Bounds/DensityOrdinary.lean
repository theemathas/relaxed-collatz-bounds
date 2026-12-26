import Bounds.DensitySharp
import Bounds.Descent
import Bounds.Loops
import Bounds.LocalVerified
import Bounds.ReplaceVerified

/-! Ordinary-prefix density theorems with all finite inputs discharged. -/

noncomputable section
namespace Bounds.Density
open RelaxedCollatz Real Finset Filter
open scoped Classical

theorem quadratic_within :
    ∃ K : ℕ, ∀ x, 2 ≤ x → Within x 1 (K * (Nat.log 2 x)^2) :=
  quadratic_of_rules localRule loopRule replaceRule

/-- A single ordinary-prefix path guarantee with sublinear excess and
sublinear terminal length, outside a stretched exponential tail. -/
theorem ordinary_finish :
    ∃ A : ℝ, 0 < A ∧ Rare 7 (fun x => ¬ OrdinaryFinish A x) := by
  obtain ⟨_,h⟩ := quadratic_within
  exact ordinary_of_quadratic h

/-- Both errors total at most ε log x, for large x. -/
theorem OrdinaryFinish.sharp {A ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, OrdinaryFinish A x →
      ∃ a b y i j f, Trace x a b y 0 ∧ Trace y i j 1 f ∧
        (↑(a+b+i+j):ℝ) ≤ (3/log (4/3)+ε)*log x ∧ (↑(i+j):ℝ) ≤ ε*log x := by
  filter_upwards [(rad_tendsto (by decide : 0 < 7)).eventually
    (eventually_ge_atTop (2*A/ε))] with x hx p
  have hu : 2*A*(rad 7 x)^6 ≤ ε*log x := by
    rw [← rad_pow (by decide : 0 < 7) x, pow_succ']
    have h := (div_le_iff₀ he).mp hx
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (rad 7 x)^6 by positivity)]
  obtain ⟨a,b,y,i,j,f,q,r,ht,hs⟩ := p
  refine ⟨a,b,y,i,j,f,q,r,?_,?_⟩ <;> push_cast
  · change _ ≤ (benchmark+ε)*_
    linarith only [ht,hu,hs]
  linarith only [hu,hs,Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]

/-- The ordinary-prefix corollary in fixed-tolerance form. The prefix
and suffix together cost at most (3/log(4/3)+ε) log x operations, and
all exceptional ups occur in the final ε log x operations. -/
theorem ordinary_prefix {ε : ℝ} (he : 0 < ε) :
    Rare 7 (fun x => ¬ ∃ a b y i j f, Trace x a b y 0 ∧ Trace y i j 1 f ∧
      (↑(a+b+i+j):ℝ) ≤ (3/log (4/3)+ε)*log x ∧ (↑(i+j):ℝ) ≤ ε*log x) := by
  obtain ⟨A,_,h⟩ := ordinary_finish
  exact h.mono_eventually (by decide)
    ((OrdinaryFinish.sharp (A := A) he).mono fun _ h => mt h)

/-- The minimum number of individual steps has a logarithmic upper
bound in natural density. -/
theorem tau_density {ε : ℝ} (he : 0 < ε) :
    ZeroDensity (fun x => (3/log (4/3)+ε)*log x < tau x) := by
  apply Rare.zero _ (by decide : 0<7)
  apply (ordinary_prefix he).mono
  intro x hx
  rintro ⟨a,b,y,i,j,f,q,r,ht,_⟩
  have hp : 0 < x := by
    by_contra! h
    have hz : x = 0 := by omega
    simp [hz,tau] at hx
  have hτ := Nat.cast_le (α := ℝ) |>.mpr (tau_le hp ((q.append r).steps hp))
  push_cast at hτ ht
  linarith only [hx,hτ,ht]

end Bounds.Density
