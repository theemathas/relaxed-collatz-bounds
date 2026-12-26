import Bounds.VariableFirst
import Bounds.LadderVariableFront

/-! Keep a record prefix of the block and compare its actual endpoint
with the logarithmic gain of the whole block. -/

noncomputable section
namespace Bounds.Variable
open Real Density Finset
open scoped Classical

variable {x a b y e i j z f : ℕ}

theorem timescale :
    1 ≤ 1+rate*log 3 ∧ 1+rate*log 3 ≤ 61 := by
  have h₁ := log_nonneg (by norm_num : (1:ℝ) ≤ 3)
  have h₂ : log 3 ≤ 2 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have h₃ := mul_le_mul rate_le h₂ h₁ (by norm_num : (0:ℝ) ≤ 30)
  exact ⟨le_add_of_nonneg_right (mul_nonneg rate_pos.le h₁),by linarith only [h₃]⟩

private theorem ideal_small (hbx : 2*(b:ℝ) ≤ log x) (hx : 0 < x)
    (hi : i ≤ b) (hj : j ≤ b) : (i:ℝ) ≤ slope i j * x := by
  have h₂ : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hu : (2:ℝ)^b * 2^j ≤ x := by
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow]
    linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg b),
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg j),hbx,
      Nat.cast_le (α:=ℝ) |>.mpr hj]
  have hi' : (i:ℝ) ≤ 2^b := by exact_mod_cast hi.trans (Nat.lt_two_pow_self (n:=b)).le
  calc
    _ ≤ 2^b := hi'
    _ ≤ (2:ℝ)^b * (slope i j * 2^j) :=
      le_mul_of_one_le_right (by positivity) (slope_floor i j)
    _ ≤ _ := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hu (slope_pos _ _).le

theorem trim (p : Trace x a b y e) (hx : 0 < x)
    (hbx : 2*(b:ℝ) ≤ log x) (hb : 200 ≤ (b:ℝ)) (ha : (a:ℝ) - b/2 ≤ b/100) :
    ∃ i j z f, Mark x i j z f ∧ f ≤ e ∧
      log z + b/50 ≤ log x ∧
      (i:ℝ)+j+rate*log z ≤ rate*log x + 30 + (1+rate*log 3)*((a:ℝ)-b/2) := by
  obtain ⟨i,j,z,f,p',hi,hj,hf,hsl⟩ := p.mark
  have ha' : a ≤ b := by
    exact_mod_cast (show (a:ℝ) ≤ b by linarith only [ha,hb])
  have hu : (z:ℝ) ≤ 2 * (slope a b * x) := by
    linarith only [p'.upper,ideal_small hbx hx (hi.trans ha') hj,
      mul_le_mul_of_nonneg_right hsl (Nat.cast_nonneg x)]
  have lz := log_le_log (Nat.cast_pos.mpr (p'.path.pos hx)) hu
  rw [log_mul (by norm_num) (mul_pos (slope_pos _ _) (Nat.cast_pos.mpr hx)).ne',
      log_mul (slope_pos _ _).ne' (by positivity),slope_log] at lz
  have h₂ : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₃ : log 3 ≤ 2 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  refine ⟨_,_,_,_,p',hf,?_,?_⟩
  · have hg := beta_lower
    unfold β at hg
    linarith only [lz,h₂,hb,mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg b),
      mul_le_mul_of_nonneg_right ha (log_nonneg (by norm_num : (1:ℝ)≤3)),
      mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg b)]
  have h := rate_eq
  unfold β at h
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr hi,Nat.cast_le (α:=ℝ) |>.mpr hj,
    mul_le_mul_of_nonneg_left lz rate_pos.le,
    mul_le_mul_of_nonneg_left h₂ rate_pos.le,rate_le,congrArg (·*(b:ℝ)) h]

theorem Front.start {m u : ℕ} (p : Front m u x) (hx : 0 < x)
    (h : 2*((340*m^2*u:ℕ):ℝ) ≤ log x) (hb : 200 ≤ ((340*m^2*u:ℕ):ℝ)) :
    ∃ i j z f, Mark x i j z f ∧ f ≤ u ∧ log z ≤ log x ∧
      (i:ℝ)+j+rate*log z + (m:ℝ)*u/8 ≤ rate*log x + 30 := by
  obtain ⟨a,y,f,hp,he,ha⟩ := p
  obtain ⟨i,j,z,g,hg,hf,hz,ht⟩ := trim hp hx h hb (by
    linarith only [ha,hb,show 0 ≤ (m:ℝ)*u by positivity])
  have h₁ := mul_le_mul_of_nonneg_left ha (zero_le_one.trans timescale.1)
  have h₂ := mul_le_mul_of_nonneg_right timescale.1 (show 0 ≤ (m:ℝ)*u by positivity)
  exact ⟨i,j,z,g,hg,hf.trans he,by linarith only [hz,hb],by linarith only [ht,h₁,h₂]⟩

end Bounds.Variable
