import Bounds.DensityCount
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Exact exponential moments for ordinary Collatz through h halvings.
The calculation holds on every arithmetic progression of odd step. -/

noncomputable section
namespace Bounds.Density
open RelaxedCollatz Real Finset Filter
open scoped Classical

/-- Number of odd shortcut steps among h shortcut iterates. -/
def ups : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1,x =>
      if x%2 = 0 then ups h (x/2) else ups h ((3*x+1)/2) + 1

theorem ups_trace (h x : ℕ) : ∃ y, Trace x (ups h x) h y 0 := by
  induction h generalizing x with
  | zero => exact ⟨x,.nil _⟩
  | succ h ih =>
    rw [ups]
    split
    next he =>
      obtain ⟨y,p⟩ := ih (x/2)
      have q := p.down
      rw [show 2*(x/2)=x by omega] at q
      exact ⟨y,q⟩
    next ho =>
      obtain ⟨y,p⟩ := ih ((3*x+1)/2)
      have q := p.down
      rw [show 2*((3*x+1)/2)=3*x+1 by omega] at q
      exact ⟨y,by simpa [ho] using q.up⟩

def mgf (t : ℝ) (h x : ℕ) : ℝ :=
  exp (t*(2*(ups h x:ℝ)-h))

theorem mgf_even {A : ℕ} (ha : A%2 = 0) (B i h : ℕ) (t : ℝ) :
    mgf t (h+1) (A+B*(2*i)) = exp (-t)*mgf t h (A/2+B*i) := by
  rw [mgf,mgf,ups,show A+B*(2*i)=A+2*(B*i) by ring,
      if_pos (by omega),show (A+2*(B*i))/2=A/2+B*i by omega,← exp_add]
  push_cast
  congr 1
  ring

theorem mgf_odd {A : ℕ} (ha : A%2 ≠ 0) (B i h : ℕ) (t : ℝ) :
    mgf t (h+1) (A+B*(2*i)) = exp t*mgf t h ((3*A+1)/2+3*B*i) := by
  rw [mgf,mgf,ups,show A+B*(2*i)=A+2*(B*i) by ring,
      if_neg (by omega),show 3*(A+2*(B*i))+1=3*A+1+2*(3*B*i) by ring,
      show (3*A+1+2*(3*B*i))/2=(3*A+1)/2+3*B*i by omega,← exp_add]
  push_cast
  congr 1
  ring

theorem sum_mgf (h A B : ℕ) (hb : B%2 ≠ 0) (t : ℝ) :
    ∑ i ∈ range (2^h), mgf t h (A+B*i) = (2*cosh t)^h := by
  induction h generalizing A B with
  | zero => simp [mgf,ups]
  | succ h ih =>
    have e (a : ℕ) (ha : a%2 = 0) :
        ∑ i ∈ range (2^h), mgf t (h+1) (a+B*(2*i)) =
        exp (-t)*(2*cosh t)^h := by
      simp_rw [mgf_even ha, ← mul_sum, ih _ B hb]
    have o (a : ℕ) (ha : a%2 ≠ 0) :
        ∑ i ∈ range (2^h), mgf t (h+1) (a+B*(2*i)) =
        exp t*(2*cosh t)^h := by
      have hb' : (3*B)%2 ≠ 0 := by omega
      simp_rw [mgf_odd ha, ← mul_sum, ih _ (3*B) hb']
    rw [pow_succ',sum_even_odd,pow_succ']
    simp_rw [show ∀ i : ℕ, A+B*(2*i+1)=A+B+B*(2*i) from fun i => by ring]
    by_cases ha : A%2 = 0
    · rw [e A ha, o (A+B) (by omega), cosh_eq]
      ring
    rw [o A ha,e (A+B) (by omega),cosh_eq]
    ring

/-- Too many ordinary upward operations. -/
def High (h : ℕ) (δ : ℝ) (x : ℕ) : Prop :=
  (1+δ)*h < 2*(ups h x:ℝ)

theorem mass_high_block (h A : ℕ) {δ : ℝ} (hd : 0 ≤ δ) :
    mass (2^h) (fun i => High h δ (A+i)) ≤
      (2:ℝ)^h * exp (-(δ^2/2)*h) := by
  apply le_of_mul_le_mul_right _ (exp_pos (δ^2*h))
  apply (mass_tilt (fun i => mgf δ h (A+i)) (fun _ => (exp_pos _).le) ?_).trans
  · have he := sum_mgf h A 1 (by omega) δ
    simp only [one_mul] at he
    rw [he, mul_pow, mul_assoc, ← exp_add]
    have ht : -(δ^2/2)*h + δ^2*h = h*(δ^2/2) := by ring
    rw [ht,exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (cosh_pos δ).le (cosh_le_exp_half_sq δ) _
  intro i _ hi
  unfold mgf
  rw [exp_le_exp,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hd
  unfold High at hi
  linarith

theorem mass_high (h M : ℕ) {δ : ℝ} (hd : 0 ≤ δ) :
    mass M (High h δ) ≤ ((M:ℝ)+2^h)*exp (-(δ^2/2)*h) := by
  have g (A : ℕ) := mass_high_block h A hd
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using mass_complete (N := M) (P := High h δ)
    (m := 2^h) (r := exp (-(δ^2/2)*h)) (by positivity)
    (exp_pos _).le (fun A => by simpa using g A)

end Bounds.Density
