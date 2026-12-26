import Bounds.ScaleInput

/-! Ordinary visits in arbitrary ternary residue classes. -/
noncomputable section
namespace Bounds.Progress
open Real Density Prefix

def ProgressLaw : Prop :=
  ∃ B U a K : ℝ, 1 ≤ B ∧ 1 ≤ U ∧ 0<a ∧ 0<K ∧
    ∀ (N e j z : ℕ) (u : ℝ), U ≤ u → B*(e+1:ℝ) ≤ log N → j ≤ 2*3^e →
    Density.mass N (fun x => ¬ ∃ t : ℕ,
      (t:ℝ) ≤ Density.benchmark * log (3^e*N:ℕ) + 10^14 * √(u*log (3^e*N:ℕ)) ∧
      Prefix.ordinary^[t] (3^e*x+j) ≤ 2^z) ≤ (N:ℝ)*K*(exp (-a*z) + 1/u^3 + 1/log N)

def OddLaw : Prop :=
  ∃ B U a K : ℝ, 1 ≤ B ∧ 1 ≤ U ∧ 0<a ∧ 0<K ∧
    ∀ (N e j z : ℕ) (u : ℝ), U ≤ u → B*(e+1:ℝ) ≤ log N → j < 3^e →
    Density.mass N (fun x => ¬ ∃ t : ℕ,
      (t:ℝ) ≤ Density.benchmark * log (3^e*N:ℕ) + 10^12 * √(u*log (3^e*N:ℕ)) ∧
      Prefix.ordinary^[t] (2*(3^e*x+j)+1) ≤ 2^z) ≤ (N:ℝ)*K*(exp (-a*z) + 1/u^3 + 1/log N)

def StrongLaw : Prop :=
  ∃ B U a K : ℝ, 1 ≤ B ∧ 1 ≤ U ∧ 0<a ∧ 0<K ∧
    ∀ (N e j z : ℕ) (u : ℝ), U ≤ u → B*(e+1:ℝ) ≤ log N → j ≤ 2*3^e →
    Density.mass N (fun x => ¬ ∃ t : ℕ,
      (t:ℝ) ≤ Density.benchmark * log (3^e*N:ℕ) + 10^14 * √(u*log (3^e*N:ℕ)) ∧
      Prefix.ordinary^[t] (3^e*x+j) ≤ 2^z) ≤ (N:ℝ)*K*(exp (-a*z) + exp (-u) + 1/log N)

def OddStrong : Prop :=
  ∃ B U a K : ℝ, 1 ≤ B ∧ 1 ≤ U ∧ 0<a ∧ 0<K ∧
    ∀ (N e j z : ℕ) (u : ℝ), U ≤ u → B*(e+1:ℝ) ≤ log N → j < 3^e →
    Density.mass N (fun x => ¬ ∃ t : ℕ,
      (t:ℝ) ≤ Density.benchmark * log (3^e*N:ℕ) + 10^12 * √(u*log (3^e*N:ℕ)) ∧
      Prefix.ordinary^[t] (2*(3^e*x+j)+1) ≤ 2^z) ≤ (N:ℝ)*K*(exp (-a*z) + exp (-u) + 1/log N)

end Bounds.Progress
