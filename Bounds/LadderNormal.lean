import Bounds.LadderPolicyPath
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Phases and Gaussian approximation

Here V denotes half the limiting variance. This normalization uses
one unit per up and one per halving.
-/

noncomputable section
namespace Bounds.Normal
open Real Finset Variable Plan Filter
open scoped Classical

def lam := log (4/3)
def r := 1-rate*log 2
def V := r^2/lam

theorem lam_pos : 0 < lam := log_pos (by norm_num)
theorem lam_eq : lam = 2*log 2-log 3 := by
  rw [lam,log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,log_pow]
  norm_num

theorem r_eq : r = -log 6/lam := by
  have hh := lam_pos
  change 1-3/lam*log 2 = _
  field_simp
  rw [show (6:ℝ)=2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith only [lam_eq]

theorem V_eq : V = (log 6)^2/(log (4/3))^3 := by
  rw [V,r_eq,←show lam=log (4/3) from rfl]
  have hp := lam_pos
  field_simp

theorem V_pos : 0<V := by
  rw [V_eq]
  have h : 0 < log 6 := log_pos (by norm_num)
  have h' : 0 < log (4/3) := lam_pos
  positivity

theorem r_small : |r| ≤ 31 := by
  unfold r
  have h₁ := mul_le_mul_of_nonneg_left Clock.log2_bounds.2 rate_pos.le
  have h₂ := mul_le_mul_of_nonneg_left Clock.log2_bounds.1 rate_pos.le
  apply abs_le.mpr
  constructor <;> linarith only [rate_le,h₁,h₂,rate_pos]

def phase (t x : ℝ) := Complex.exp (((t*x:ℝ):ℂ)*Complex.I)

@[simp] theorem modulus (t x : ℝ) : ‖phase t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[simp] theorem at_zero (x : ℝ) : phase 0 x = 1 := by simp [phase]

theorem phase_add (t x y : ℝ) : phase t (x+y) = phase t x * phase t y := by
  rw [phase,phase,phase,←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_sub (t x y : ℝ) : phase t (x-y) = phase t x * phase t (-y) := by
  rw [sub_eq_add_neg,phase_add]

theorem phase_dist (t x y : ℝ) :
    ‖phase t x - phase t y‖ ≤ 2*|t| * |x-y| := by
  have h : ‖phase t x - phase t y‖ = ‖phase t (x-y)-1‖ := by
    rw [←show (phase t (x-y)-1)*phase t y = phase t x-phase t y by
      rw [sub_mul,one_mul,←phase_add,sub_add_cancel],norm_mul,modulus,mul_one]
  have hn : ‖(((t*(x-y):ℝ):ℂ)*Complex.I)‖ = |t| * |x-y| := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  rcases le_total (|t| * |x-y|) 1 with ht|ht
  · rw [h,mul_assoc,←hn]
    exact Complex.norm_exp_sub_one_le (hn.trans_le ht)
  apply (norm_sub_le ..).trans
  rw [modulus,modulus]
  linarith only [ht]

theorem exp_dist {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |exp x-exp y| ≤ |x-y| := by
  have h₁ {a b : ℝ} (h : a ≤ 0) : exp a-exp b ≤ |a-b| := by
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (b-a)) (exp_pos a).le
    rw [←exp_add,sub_add_cancel] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right (le_abs_self (a-b)) (exp_pos a).le,
      mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr h) (abs_nonneg (a-b))]
  apply abs_le.mpr
  have h₂ := h₁ (b:=x) hy
  rw [abs_sub_comm] at h₂
  exact ⟨by linarith only [h₂],h₁ hx⟩

def damp (L t : ℝ) := exp (-(V*t^2)*L)
def model (L t : ℝ) := phase t (rate*L) * (damp L t:ℂ)

theorem damp_unit {L : ℝ} (hL : 0≤L) (t : ℝ) : ‖(damp L t:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,damp,abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg V_pos.le (sq_nonneg _))) hL)

theorem model_zero (L : ℝ) : model L 0 = 1 := by simp [model,damp]
theorem model_unit {L : ℝ} (hL : 0≤L) (t : ℝ) : ‖model L t‖ ≤ 1 := by
  rw [model,norm_mul,modulus,one_mul]
  exact damp_unit hL _

def mean (f : ℕ → ℕ) (N : ℕ) (t : ℝ) :=
  (∑ x ∈ range N, phase t (f x))/(N:ℂ)

def odd (N R : ℕ) := mean (fun x => score R (2*x+1)) N

theorem mean_zero (f : ℕ → ℕ) {N : ℕ} (hn : 0<N) : mean f N 0 = 1 := by
  simp [mean,nsmul_eq_mul,hn.ne']

theorem cont (f : ℕ → ℕ) (N : ℕ) : Continuous (mean f N) := by
  unfold mean phase
  fun_prop

theorem cont_model (L : ℝ) : Continuous (model L) := by
  unfold model phase damp
  fun_prop

end Bounds.Normal
