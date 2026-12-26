import Bounds.VariableScale

/-! Uniform tests at each halving time on the original integer
interval. The tail is proportional to the remaining logarithmic
scale, so the tests can be combined by weighted double counting. -/

noncomputable section
namespace Bounds.Variable
open Density Real Finset
open scoped Classical

def coeff (P K : ℝ) := P+2*K+3

def Test (A Q E L : ℝ) (j x : ℕ) :=
  let s := remain L j
  0 < s ∧ 10*A*size E L ≤ s ∧
  Window (seed A E L j) j (horizon s) E (Q*scaleG E L s) x

variable {E L s P K A : ℝ} {N j : ℕ}

theorem coeff_pos (p : Law P K) : 1 ≤ coeff P K := by
  unfold coeff
  linarith only [p.hp,p.hk]

theorem scale_identity (hE : 0 ≤ E) (hs : 0 < s) (L : ℝ) :
    (scaleG E L s/s) * scaleG E L s = E * (√L/√s) := by
  have hh : (scaleG E L s)^2 = E*√L*√s := sq_sqrt (by positivity)
  rw [div_mul_eq_mul_div,←sq,hh]
  field_simp
  rw [sq_sqrt hs.le]

theorem price_test (p : Law P K) (hE : 1 ≤ E) (hs : 0 < s) (hr : s ≤ L) :
    P*E + K*(1+(scaleG E L s/s)^2*horizon s) + 3*E*(√L/√s) ≤
      (scaleG E L s/s)*(coeff P K*scaleG E L s) := by
  have h₀ : 0 < E := lt_of_lt_of_le zero_lt_one hE
  have h₁ : 1 ≤ √L/√s := (one_le_div (by positivity)).mpr (sqrt_le_sqrt hr)
  have h₂ : E ≤ E*(√L/√s) := le_mul_of_one_le_right h₀.le h₁
  have h₃ : (horizon s:ℝ) ≤ s := (Nat.floor_le (by positivity : 0 ≤ s/4)).trans
    (by linarith only [hs])
  have h₄ : (scaleG E L s/s)^2*s = E*(√L/√s) := by
    rw [sq,mul_assoc,div_mul_cancel₀ _ hs.ne',scale_identity h₀.le hs]
  have h₅ : (scaleG E L s/s)^2*horizon s ≤ E*(√L/√s) :=
    (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)).trans h₄.le
  have h₆ : 0 ≤ P := zero_le_one.trans p.hp
  have h₇ : 0 ≤ K := zero_le_one.trans p.hk
  rw [mul_left_comm (_/s) (coeff P K),scale_identity h₀.le hs]
  unfold coeff
  linarith only [mul_le_mul_of_nonneg_left h₂ h₆,mul_le_mul_of_nonneg_left (hE.trans h₂) h₇,
    mul_le_mul_of_nonneg_left h₅ h₇]

theorem scale_exp (hE : 1 ≤ E) (hs : 0 < s) (hr : s ≤ L) :
    exp (-(3*E*(√L/√s))) ≤ s/L*exp (-E) := by
  have hL := hs.trans_le hr
  let q := √L/√s
  have hq : 1 ≤ q := (one_le_div (by positivity)).mpr (sqrt_le_sqrt hr)
  have hq' : 0 < q := zero_lt_one.trans_le hq
  have h₁ : q^2 = L/s := by
    unfold q
    rw [div_pow,sq_sqrt hL.le,sq_sqrt hs.le]
  have h₂ : exp (-(log (q^2))) = s/L := by
    rw [exp_neg,exp_log (by positivity),h₁,inv_div]
  rw [←h₂,←exp_add,exp_le_exp,log_pow]
  norm_num only [Nat.cast_ofNat]
  change -(3*E*q) ≤ _
  linarith only [log_le_sub_one_of_pos hq',
    mul_le_mul_of_nonneg_left hE hq'.le,
    mul_le_mul_of_nonneg_left hq (show 0 ≤ E by linarith)]

theorem mass_test (p : Law P K) (hN : 0 < N) (hL : L = log N)
    (hA : 0 ≤ A) (hE : 1 ≤ E) (j : ℕ) :
    mass N (Test A (coeff P K) E L j) ≤
      3*N*(max (remain L j) 0/L * exp (-E)) := by
  have hp : 0 ≤ L := by rw [hL]; exact log_nat_nonneg _
  by_cases hs : 0 < remain L j ∧ 10*A*size E L ≤ remain L j
  · rw [max_eq_left hs.1.le]
    have h : 0 < scaleG E L (remain L j)/remain L j := by
      have h₁ := hs.1
      have h₂ : 0 < E := by linarith
      have h₃ := hs.1.trans_le (remain_le L j)
      unfold scaleG
      positivity
    apply le_trans (mass_mono le_rfl (fun _ _ h => h.2.2))
    exact (mass_window p h (enough_bits hN hL hA hs.1.le hs.2)
      (price_test p hE hs.1 (remain_le L j))).trans
      (mul_le_mul_of_nonneg_left (scale_exp hE hs.1 (remain_le L j)) (by positivity))
  rw [mass_zero (fun _ _ h => hs ⟨h.1,h.2.1⟩)]
  positivity

theorem mass_first (p : Law P K) (hN : 0 < N) (hL : L = log N)
    (hA : 0 ≤ A) (hE : 1 ≤ E) :
    mass N (Test A (coeff P K) E L 0) ≤ 3*N*exp (-E) := by
  apply (mass_test p hN hL hA hE 0).trans
  have hp : 0 ≤ L := by rw [hL]; exact log_nat_nonneg _
  rw [remain,Nat.cast_zero,mul_zero,sub_zero,max_eq_left hp]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (exp_pos _).le (div_self_le_one L)) (by positivity)

end Bounds.Variable
