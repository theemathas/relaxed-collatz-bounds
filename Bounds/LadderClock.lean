import Bounds.LadderClockAll
import Bounds.LadderClockPrefix

/-!
# Uniform running cost on the whole ordinary prefix

Physical time counts every operation. The same square-root scale
bounds both directions all the way to the small target.
-/

noncomputable section
namespace Bounds.Clock
open Real Density Variable Finset
open scoped Classical

def Accurate (C : ℝ) (z x : ℕ) : Prop :=
  ∃ t : ℕ, Prefix.ordinary^[t] x ≤ 2^z ∧
    ∀ k ≤ t, |(k:ℝ)+rate*log (Prefix.ordinary^[k] x)-rate*log x| ≤ C*√(z*log x)

theorem uniform :
    ∃ C a K : ℝ, 0<C ∧ 0<a ∧ 0<K ∧ ∀ z N : ℕ, 1≤z →
      mass N (fun x => ¬Accurate C z x) ≤ (N:ℝ)*K*exp (-a*z) := by
  obtain ⟨D,hD,h⟩ := prefixes
  obtain ⟨c,K,hc,hK,h'⟩ := all_bound
  let a := min c 1
  have ha : 0<a := by unfold a; positivity
  refine ⟨D+10^14,a,K+100000,by positivity,ha,by positivity,?_⟩
  intro z N hz
  have h₁ := h N z (by exact_mod_cast hz)
  have h₂ := h' z N
  refine le_trans (mass_mono le_rfl ?_) ((mass_or ..).trans ((add_le_add h₁ h₂).trans ?_))
  · intro x _ hp
    rw [or_iff_not_imp_left]
    intro hl hu
    obtain ⟨t,ht,hh⟩ := hu
    apply hp
    refine ⟨t,ht,fun k hk => abs_le.mpr ⟨?_,?_⟩⟩
    · obtain ⟨i,j,p,he⟩ := Resample.ordinary_trace x k
      have hv : rate*log x ≤ (i:ℝ)+j+rate*log (Prefix.ordinary^[k] x)+
          D*√(((z:ℝ)+(↑(0:ℕ)))*log x) :=
        le_of_not_gt (fun h => hl ⟨_,_,_,_,p,h⟩)
      have hh' : (i:ℝ)+j=k := by exact_mod_cast he
      rw [Nat.cast_zero,add_zero] at hv
      linarith only [hv,hh',sqrt_nonneg (z*log x)]
    linarith only [hh k hk,mul_nonneg hD.le (sqrt_nonneg (z*log x))]
  have h₃ : -(z:ℝ) ≤ -a*z := by
    linarith only [mul_le_mul_of_nonneg_right (show a≤1 from min_le_right ..) (Nat.cast_nonneg z)]
  have h₄ : -c*z ≤ -a*z :=
    mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (Nat.cast_nonneg z)
  linarith only [mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₃)
      (show (0:ℝ) ≤ 100000*N by positivity),
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₄) (show 0 ≤ N*K by positivity)]

#print axioms uniform
end Bounds.Clock
