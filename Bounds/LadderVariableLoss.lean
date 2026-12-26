import Bounds.LadderVariableJourney

/-! Absorb the polynomial factors from projecting to every record. -/

noncomputable section
namespace Bounds.Variable
open Real Density Finset
open scoped Classical

variable {N T : ℕ} {L M : ℝ}

def Early (L : ℝ) (x : ℕ) := ¬ (0 < x ∧ L ≤ 2*log x)

theorem early_mass (hN : 0 < N) (hl : L = log N) (hm : M ≤ L) :
    mass N (Early L) ≤ 2*N*exp (-M/2) := by
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr hN
  have hu : N*exp (-M/2) = exp (L-M/2) := by
    rw [hl,sub_eq_add_neg,exp_add,exp_log hn,neg_div]
  have hh : 1 ≤ N*exp (-M/2) := by
    rw [hu]
    exact one_le_exp (by linarith only [hm,hl,log_nat_nonneg N])
  have hb (x) (hx : Early L x) : (x:ℝ) ≤ N*exp (-M/2) := by
    by_cases hp : 0 < x
    · rw [hu,←log_le_iff_le_exp (Nat.cast_pos.mpr hp)]
      have h : 2*log x < L := lt_of_not_ge (fun h => hx ⟨hp,h⟩)
      linarith
    rw [Nat.eq_zero_of_le_zero (not_lt.mp hp),Nat.cast_zero]
    positivity
  have h : mass N (Early L) ≤ N*exp (-M/2)+1 :=
    mass_width (by positivity) (fun _ _ _ hj =>
      (hb _ hj).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  linarith only [h,hh]

theorem transfer_room (hl : 1 ≤ L) (ht : (T:ℝ) ≤ 30*L+1)
    (hm : 1000*(1+log L) ≤ M) :
    (T:ℝ) ≤ exp M ∧ (T+1:ℝ)^4 ≤ exp (M/4) := by
  have hp := zero_lt_one.trans_le hl
  have h : log ((T:ℝ)+1) ≤ 31+log L := by
    calc
      _ ≤ log (32*L) := log_le_log (by positivity) (by linarith)
      _ ≤ _ := by
        rw [log_mul (by norm_num) hp.ne']
        linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)]
  have h' := log_nonneg hl
  constructor
  · apply le_trans (le_add_of_nonneg_right zero_le_one)
    rw [←log_le_iff_le_exp (by positivity : 0 < (T:ℝ)+1)]
    linarith only [h,h',hm]
  rw [←log_le_iff_le_exp (by positivity),log_pow]
  norm_num
  linarith only [h,h',hm]

theorem danger_small (h : ((T:ℝ)+1)^4 ≤ exp (M/4)) (hm : 1 ≤ M) (N : ℕ) :
    mass N (Dangerous M T) ≤ 4*N*exp (-M/4) := by
  apply (danger_mass hm N T).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
  rw [←exp_add]
  exact le_of_eq (by ring_nf)

theorem front_small {b u : ℕ} {d : ℝ}
    (hN : 0 < N) (hl : L = log N) (hb : 4*(b:ℝ) ≤ L)
    (hd : M ≤ d*u/2) :
    ((N:ℝ)+2^b)*exp (-d*u/8) ≤ 2*N*exp (-M/4) := by
  have h₂ : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hp : (2:ℝ)^b ≤ N := by
    rw [←log_le_log_iff (by positivity) (by positivity),log_pow]
    linarith only [hl,hb,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg b),Nat.cast_nonneg (α:=ℝ) b]
  apply mul_le_mul _ _ (exp_pos _).le (by positivity)
  · linarith only [hp]
  rw [exp_le_exp]
  linarith only [hd]

end Bounds.Variable
