import Bounds.LadderTallyPolicy

/-!
# Mean corrections and joint scaling for arbitrary operation weights
-/

noncomputable section
namespace Bounds.Tally
open Real Density Plan Variable Finset
open scoped Classical

variable {U D : ℕ → ℕ} {R x i j : ℕ} {C K : ℝ}

theorem shift_log (N : ℕ) : (∑ i ∈ range N, (log N-log i)) ≤ 2*N := by
  suffices h : (∑ i ∈ range N, (log N-log i)) ≤ N+log N by
    rcases Nat.eq_zero_or_pos N with hN|hN
    · simp [hN]
    linarith only [h,log_le_sub_one_of_pos (Nat.cast_pos.mpr hN)]
  induction N with
  | zero => simp
  | succ N ih =>
    have hh : (N:ℝ)*(log (N+1:ℕ)-log N) ≤ 1 := by
      rcases Nat.eq_zero_or_pos N with hN|hN
      · simp [hN]
      have h := log_le_sub_one_of_pos (by positivity : (0:ℝ)<(N+1:ℕ)/N)
      rw [log_div (by positivity) (by positivity)] at h
      apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N)).trans
      field_simp
      push_cast
      linarith
    rw [sum_range_succ]
    simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at ih ⊢
    push_cast at *
    linarith only [ih,hh]

def error (U D : ℕ → ℕ) (N i : ℕ) := U i*log 3-D i*log 2+log N

theorem control (h : ∀ N : ℕ, (∑ i ∈ range N, |residual U D i|) ≤ N*K) (N : ℕ) :
    (∑ i ∈ range N, |error U D N i|) ≤ N*(K+2) := by
  apply le_trans (b:=∑ i ∈ range N, (|residual U D i|+(log N-log i)))
  · apply sum_le_sum
    intro i hi
    have hl : log i ≤ log N := by
      rcases Nat.eq_zero_or_pos i with hi'|hi'
      · simpa [hi'] using log_nat_nonneg N
      exact log_le_log (Nat.cast_pos.mpr hi') (Nat.cast_le.mpr (mem_range.mp hi).le)
    rw [show error U D N i = residual U D i+(log N-log i) by unfold residual error;ring]
    exact (abs_add_le ..).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hl)])
  rw [sum_add_distrib]
  linarith only [h N,shift_log N]

def weight (u v : ℝ) := u*log 2+v*log 3

def center (u v : ℝ) := (u+2*v)/log (4/3)

def cost (U D : ℕ → ℕ) (u v : ℝ) (i : ℕ) := u*U i+v*D i

theorem identity (p : Played R U D) (N i : ℕ) (u v : ℝ) :
    log 6*(cost U D u v i-center u v*log N) =
      weight u v*(duration R i-rate*log N)+(u-v)*error U D N i := by
  have hp : 0 < log (4/3) := log_pos (by norm_num)
  rw [←p.sum i,Nat.cast_add,center,weight,rate,cost,error]
  field_simp
  rw [show (6:ℝ)=2*3 by norm_num,log_mul (by norm_num) (by norm_num),
    log_four_thirds]
  ring

theorem avg (p : Played R U D) (hp : Policy R C)
    (h : ∀ N : ℕ, (∑ i ∈ range N, |error U D N i|) ≤ N*K)
    (u v : ℝ) (N : ℕ) :
    |(∑ i ∈ range N, cost U D u v i)-N*(center u v*log N)| ≤
      N*((|weight u v| * C+|u-v| * K)/log 6) := by
  have h₁ : log 6*((∑ i ∈ range N, cost U D u v i)-N*(center u v*log N)) =
      weight u v*((∑ i ∈ range N, (duration R i:ℝ))-N*(rate*log N))+
        (u-v)*(∑ i ∈ range N, error U D N i) := by
    have he := sum_congr (show range N=range N from rfl)
      (fun i _ => identity p N i u v)
    simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at he
    rw [mul_left_comm (N:ℝ) (center u v) (log N),mul_left_comm (N:ℝ) rate (log N)]
    exact he
  have hh : 0 < log 6 := log_pos (by norm_num)
  rw [←mul_div_assoc,le_div_iff₀ hh,mul_comm _ (log 6),
    ←abs_of_pos hh,←abs_mul,h₁]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add
    (mul_le_mul_of_nonneg_left (hp N).2.1 (abs_nonneg (weight u v)))
    (mul_le_mul_of_nonneg_left
      ((abs_sum_le_sum_abs ..).trans (h N)) (abs_nonneg (u-v)))).trans_eq
  ring

#print axioms avg
end Bounds.Tally
