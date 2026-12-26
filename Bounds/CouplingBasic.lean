import Bounds.PriceMean

/-! Comparing ordinary trajectories on the same fresh dyadic input.
The first trajectory already paid for d ups. -/

noncomputable section
namespace Bounds.Coupling
open Density Real Finset

def move (x : ℕ) := (3^(x%2)*x + x%2)/2

def after : ℕ → ℕ → ℕ
  | 0,x => x
  | j+1,x => after j (move x)

def half (q : ℝ) := (1+q)/2

def pair (q : ℝ) (b d x y s : ℕ) := avg b fun z =>
  max (q^(d+ups b (x+3^d*s*z))) (q^(ups b (y+s*z)))

def gap (d x y : ℕ) : ℝ := (x:ℝ)/3^d-y
def amp (d x y : ℕ) := √|gap d x y|

variable {x y i j b d s : ℕ} {q : ℝ}

theorem odd (hs : s%2 ≠ 0) (d : ℕ) : (3^d*s)%2 ≠ 0 := by
  rw [Nat.mul_mod,Nat.pow_mod,show 3%2=1 by decide,one_pow,show 1%2=1 by decide,one_mul,Nat.mod_mod]
  exact hs

theorem move_eq (x : ℕ) : 2*move x = 3^(x%2)*x + x%2 := by
  unfold move
  rcases show x%2 = 0 ∨ x%2 = 1 by omega with h|h <;> rw [h] <;> norm_num <;> omega

theorem ups_next (j x : ℕ) : ups (j+1) x = x%2 + ups j (move x) := by
  rw [ups,move]
  rcases show x%2 = 0 ∨ x%2 = 1 by omega with h|h <;> simp [h,add_comm]

theorem move_shift (x z : ℕ) : move (x+2*z) = move x + 3^(x%2)*z := by
  have h := move_eq (x+2*z)
  rw [Nat.add_mul_mod_self_left,mul_add,mul_left_comm (3^(x%2)) 2] at h
  have := move_eq x
  omega

theorem ups_plus (j b x z : ℕ) : ups (j+b) (x+2^j*z) =
    ups j x + ups b (after j x+3^(ups j x)*z) := by
  induction j generalizing x z with
  | zero => simp [ups,after]
  | succ j ih =>
    rw [Nat.succ_add,ups_next,pow_succ',mul_assoc,move_shift,Nat.add_mul_mod_self_left,
      mul_left_comm (3^(x%2)) (2^j),ih,ups_next,after,pow_add,mul_comm (3^(x%2)) (3^(ups j (move x))),mul_assoc,Nat.add_assoc]

theorem ups_prefix (j x z : ℕ) : ups j (x+2^j*z) = ups j x := by
  simpa [ups] using ups_plus j 0 x z

theorem ups_mod (b x : ℕ) : ups b (x%2^b) = ups b x := by
  simpa only [Nat.mod_add_div] using (ups_prefix b (x%2^b) (x/2^b)).symm

theorem gap_shift (d x y s : ℕ) : gap d (x+3^d*s) (y+s) = gap d x y := by
  unfold gap
  push_cast
  field_simp
  ring

theorem amp_shift (d x y s : ℕ) : amp d (x+3^d*s) (y+s) = amp d x y := by
  rw [amp,amp,gap_shift]

theorem amp_symm (x y : ℕ) : amp 0 x y = amp 0 y x := by
  simp only [amp,gap,pow_zero,div_one,abs_sub_comm]

theorem half_pos (h : 0 ≤ q) : 0 < half q := by unfold half; positivity

theorem half_le (h : q ≤ 1) : half q ≤ 1 := by unfold half; linarith

theorem ordinary (_hq : 0 ≤ q) (b x : ℕ) (hs : s%2 ≠ 0) :
    avg b (fun z => q^ups b (x+s*z)) = (half q)^b := by
  induction b generalizing x s with
  | zero => simp [avg,ups]
  | succ b ih =>
    rw [pow_succ',Nat.add_comm b 1,avg_split]
    have h (u : ℕ) : avg b (fun z => q^ups (1+b) (x+s*(u+2^1*z))) =
        q^(ups 1 (x+s*u)) * half q ^ b := by
      have h₀ (z : ℕ) : x+s*(u+2^1*z) = (x+s*u)+2^1*(s*z) := by ring
      simp_rw [h₀,ups_plus,pow_add,← mul_assoc]
      rw [avg,← Finset.mul_sum,mul_div_assoc]
      exact congrArg (q^(ups 1 (x+s*u))*·) (ih _ (odd hs _))
    simp_rw [h]
    simp only [avg,pow_one,sum_range_succ,sum_range_zero,zero_add,mul_zero,add_zero,mul_one]
    rw [ups_next,ups_next,ups,ups,add_zero,add_zero]
    unfold half
    rcases show (x%2=0 ∧ (x+s)%2=1) ∨ (x%2=1 ∧ (x+s)%2=0) by omega with h|h <;>
      rw [h.1,h.2] <;> ring

theorem same (hq : 0 ≤ q) (b x : ℕ) (hs : s%2 ≠ 0) :
    pair q b 0 x x s = half q ^ b := by
  simpa only [pair,pow_zero,one_mul,zero_add,max_self] using ordinary hq b x hs

theorem pair_symm (q : ℝ) (b x y s : ℕ) :
    pair q b 0 x y s = pair q b 0 y x s := by simp only [pair,pow_zero,one_mul,zero_add,max_comm]

end Bounds.Coupling
