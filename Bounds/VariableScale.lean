import Bounds.VariableWindow

/-! Parabolic scales for a first-passage barrier. The remaining log
scale at halving j is L - βj. The fourth-root taper makes the test
probabilities summable even for a fixed exception budget. -/

noncomputable section
namespace Bounds.Variable
open Density Real Finset

def β := log 2 - log 3/2

theorem beta_lower : 1/20 ≤ β := by
  have h := log_le_log (by norm_num : (0:ℝ)<3^3) (by norm_num : (3:ℝ)^3 ≤ 2^5)
  rw [log_pow,log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
  rw [log_div (by norm_num) (by norm_num),log_one] at h₂
  unfold β
  linarith only [h,h₂]

theorem beta_pos : 0 < β := lt_of_lt_of_le (by norm_num) beta_lower

theorem beta_upper : β ≤ 1 := by
  unfold β
  linarith only [log_nonneg (by norm_num : (1:ℝ) ≤ 3),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

def remain (L : ℝ) (b : ℕ) := L - β*b

def scaleG (E L s : ℝ) := √(E*√L*√s)

def size (E L : ℝ) := √(E*L)

def barrier (A E L s : ℝ) := A*(2*size E L-scaleG E L s)

def horizon (s : ℝ) := ⌊s/4⌋₊

def seed (A E L : ℝ) (j : ℕ) := ⌈(j:ℝ)/2-barrier A E L (remain L j)⌉₊

variable {L E s r A : ℝ} {j b : ℕ}

theorem remain_le (L : ℝ) (j : ℕ) : remain L j ≤ L :=
  sub_le_self _ (mul_nonneg beta_pos.le (Nat.cast_nonneg _))

theorem remain_anti (L : ℝ) (hj : j ≤ b) : remain L b ≤ remain L j :=
  sub_le_sub_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) beta_pos.le) _

theorem scale_self (E : ℝ) (hL : 0 ≤ L) : scaleG E L L = size E L := by
  rw [scaleG,mul_assoc,mul_self_sqrt hL]
  rfl

theorem scale_mono (hE : 0 ≤ E) (hs : s ≤ r) (L : ℝ) :
    scaleG E L s ≤ scaleG E L r :=
  sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hs) (by positivity))

theorem barrier_lower (hA : 0 ≤ A) (hE : 0 ≤ E) (hL : 0 ≤ L) (hs : s ≤ L) :
    A*size E L ≤ barrier A E L s := by
  have h := scale_mono hE hs L
  rw [scale_self E hL] at h
  unfold barrier
  exact mul_le_mul_of_nonneg_left (by linarith only [h]) hA

theorem barrier_upper (hA : 0 ≤ A) (E L s : ℝ) :
    barrier A E L s ≤ 2*A*size E L := by
  have h : 0 ≤ scaleG E L s := sqrt_nonneg _
  unfold barrier
  linarith only [mul_nonneg hA h]

theorem barrier_anti (hA : 0 ≤ A) (hE : 0 ≤ E) (hs : s ≤ r) (L : ℝ) :
    barrier A E L r ≤ barrier A E L s :=
  mul_le_mul_of_nonneg_left (sub_le_sub_left (scale_mono hE hs L) _) hA

theorem scale_drop (hE : 0 ≤ E) (hs : 0 ≤ s) (hr : 10000*s ≤ 9999*r) (L : ℝ) :
    1000000*scaleG E L s ≤ 999999*scaleG E L r := by
  have hr' : 0 ≤ r := by linarith only [hs,hr]
  have h : 100000*√s ≤ 99999*√r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt hs,sq_sqrt hr']
    linarith only [hr,hr']
  have h₁ : (1000000:ℝ)^2*√s ≤ (999999:ℝ)^2*√r := by
    linarith only [h,sqrt_nonneg r]
  unfold scaleG
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ E*√L by positivity)]

theorem barrier_gap {Q : ℝ} (hQ : 0 ≤ Q) (hA : 1000000*Q ≤ A)
    (hE : 0 ≤ E) (hs : 0 ≤ s) (hr : 10000*s ≤ 9999*r) (L : ℝ) :
    Q*scaleG E L r ≤ barrier A E L s - barrier A E L r := by
  have h₁ : scaleG E L s ≤ scaleG E L r :=
    scale_mono hE (by linarith only [hs,hr]) _
  unfold barrier
  linarith only [mul_le_mul_of_nonneg_left (scale_drop hE hs hr L) hQ,
    mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr h₁)]

theorem enough_bits {N : ℕ} (hN : 0 < N) (hL : L = log N) (hA : 0 ≤ A)
    (hj : 0 ≤ remain L j) (hs : 10*A*size E L ≤ remain L j) :
    2^(j+horizon (remain L j)) ≤ 3^(seed A E L j)*N := by
  have p₂ := log_pos (by norm_num : (1:ℝ)<2)
  have p₃ := log_pos (by norm_num : (1:ℝ)<3)
  have h₁ : (j:ℝ)/2-barrier A E L (remain L j) ≤ seed A E L j := Nat.le_ceil _
  have h₂ : (horizon (remain L j):ℝ) ≤ remain L j/4 := Nat.floor_le (by positivity)
  have h₃ : (j:ℝ)/2-2*A*size E L ≤ seed A E L j := by
    linarith only [h₁,barrier_upper hA E L (remain L j)]
  have h₄ : (horizon (remain L j):ℝ)*log 2 ≤ remain L j/4 := by
    linarith only [h₂,mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
      (Nat.cast_nonneg (α:=ℝ) (horizon (remain L j)))]
  have h₅ := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3))
    (mul_nonneg hA (show 0 ≤ size E L from sqrt_nonneg _))
  have h₆ : remain L j = L - (log 2-log 3/2)*j := rfl
  suffices (2:ℝ)^(j+horizon (remain L j)) ≤ 3^(seed A E L j)*(N:ℝ) by exact_mod_cast this
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_add]
  linarith only [h₄,h₅,h₆,hs,hj,hL,mul_le_mul_of_nonneg_right h₃ p₃.le]

end Bounds.Variable
