import Bounds.LadderClockScale
import Bounds.LadderCapLift

/-!
# Early prefix deviations for ordinary trajectories

The maximal parity deviation up to h halvings has the same Chernoff
upper bound as at one time. Split by the first fair bit and stop testing
as soon as the residual threshold becomes nonpositive.
-/

noncomputable section
namespace Bounds.Peak
open Real Density Finset Clock Variable
open scoped Classical

variable {h b a x y e N d : ℕ} {t D u : ℝ}

def HighAt (h : ℕ) (D : ℝ) (x : ℕ) : Prop :=
  ∃ b ≤ h, D ≤ 2*(ups b x:ℝ)-b

theorem even {A : ℕ} (ha : A%2 = 0) (B i : ℕ) (hd : 0 < D)
    (p : HighAt (h+1) D (A+B*(2*i))) : HighAt h (D+1) (A/2+B*i) := by
  obtain ⟨b,hb,hb'⟩ := p
  rw [show A+B*(2*i)=A+2*(B*i) by ring] at hb'
  cases b with
  | zero =>
    simp [ups] at hb'
    linarith only [hb',hd]
  | succ b =>
    rw [ups,if_pos (by omega),show (A+2*(B*i))/2=A/2+B*i by omega] at hb'
    push_cast at hb'
    exact ⟨b,by omega,by linarith only [hb']⟩

theorem odd {A : ℕ} (ha : A%2 ≠ 0) (B i : ℕ) (hd : 0 < D)
    (p : HighAt (h+1) D (A+B*(2*i))) : HighAt h (D-1) ((3*A+1)/2+3*B*i) := by
  obtain ⟨b,hb,hb'⟩ := p
  rw [show A+B*(2*i)=A+2*(B*i) by ring] at hb'
  cases b with
  | zero =>
    simp [ups] at hb'
    linarith only [hb',hd]
  | succ b =>
    rw [ups,if_neg (by omega),show 3*(A+2*(B*i))+1=3*A+1+2*(3*B*i) by ring,
      show (3*A+1+2*(3*B*i))/2=(3*A+1)/2+3*B*i by omega] at hb'
    push_cast at hb'
    exact ⟨b,by omega,by linarith only [hb']⟩

theorem fair (ht : 0 ≤ t) (h A B : ℕ) (hb : B%2 ≠ 0) (D : ℝ) :
    mass (2^h) (fun i => HighAt h D (A+B*i)) ≤ (2*cosh t)^h * exp (-t*D) := by
  induction h generalizing A B D with
  | zero =>
    by_cases hd : D ≤ 0
    · simpa using (mass_le (2^0) (fun i => HighAt 0 D (A+B*i))).trans
        (by simpa using one_le_exp (show 0 ≤ -t*D from
          mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht) hd) :
          ((2^0:ℕ):ℝ) ≤ exp (-t*D))
    rw [mass_zero]
    · positivity
    intro i _ hp
    obtain ⟨b,hb,hb'⟩ := hp
    simp [Nat.eq_zero_of_le_zero hb,ups,hd] at hb'
  | succ h ih =>
    rcases le_or_gt D 0 with hd|hd
    · apply (mass_le ..).trans
      push_cast
      apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_exp
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht) hd)))
      exact pow_le_pow_left₀ (by norm_num)
        (le_mul_of_one_le_right (by norm_num) (show 1 ≤ cosh t by
          rw [cosh_eq]
          linarith only [add_one_le_exp t,add_one_le_exp (-t)])) _
    have h₁ (a : ℕ) (ha : a%2=0) :
        mass (2^h) (fun i => HighAt (h+1) D (a+B*(2*i))) ≤
          (2*cosh t)^h * exp (-t*(D+1)) :=
      (mass_mono le_rfl (fun i _ hp => even ha B i hd hp)).trans (ih (a/2) B hb (D+1))
    have h₂ (a : ℕ) (ha : a%2≠0) :
        mass (2^h) (fun i => HighAt (h+1) D (a+B*(2*i))) ≤
          (2*cosh t)^h * exp (-t*(D-1)) :=
      (mass_mono le_rfl (fun i _ hp => odd ha B i hd hp)).trans
        (ih ((3*a+1)/2) (3*B) (by omega) (D-1))
    have he : mass (2^(h+1)) (fun i => HighAt (h+1) D (A+B*i)) =
        mass (2^h) (fun i => HighAt (h+1) D (A+B*(2*i))) +
        mass (2^h) (fun i => HighAt (h+1) D ((A+B)+B*(2*i))) := by
      simp only [mass_eq,pow_succ',sum_even_odd,
        show ∀ i, A+B*(2*i+1)=A+B+B*(2*i) from fun i => by ring]
    have h₃ : (2*cosh t)^h * exp (-t*(D+1)) + (2*cosh t)^h * exp (-t*(D-1))
        = (2*cosh t)^(h+1)*exp (-t*D) := by
      rw [pow_succ,show -t*(D+1) = -t*D + -t by ring,show -t*(D-1) = -t*D+t by ring,
        exp_add,exp_add,cosh_eq]
      ring
    rw [he,←h₃]
    by_cases ha : A%2=0
    · exact add_le_add (h₁ _ ha) (h₂ _ (by omega))
    rw [add_comm]
    exact add_le_add (h₁ _ (by omega)) (h₂ _ ha)

theorem high (hu : 0 < u) (hh : 0 < h) (N : ℕ) :
    mass N (HighAt h (4*√(u*h))) ≤ ((N:ℝ)+2^h)*exp (-u) := by
  have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
  let t := √(u/h)
  have ht : 0 ≤ t := sqrt_nonneg _
  have h₁ : t^2*h = u := by
    unfold t
    rw [sq_sqrt (by positivity),div_mul_cancel₀ _ hh'.ne']
  have h₂ : t*√(u*h)=u := by
    unfold t
    rw [←sqrt_mul (by positivity),div_mul_eq_mul_div,mul_comm u (u*(h:ℝ)),mul_assoc,
      mul_comm (h:ℝ) u,←mul_assoc,mul_div_cancel_right₀ _ hh'.ne',←sq,sqrt_sq hu.le]
  apply (mass_complete (m:=2^h) (by positivity) (exp_pos (-u)).le ?_).trans
  · push_cast; exact le_rfl
  intro A
  have hf := fair ht h A 1 (by omega) (4*√(u*h))
  simp only [one_mul] at hf
  apply hf.trans
  push_cast
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (cosh_pos _).le
    (cosh_le_exp_half_sq _) _) (exp_pos _).le)
  rw [←exp_nat_mul,←exp_add,exp_le_exp]
  linarith only [h₁,h₂,hu]

end Bounds.Peak
