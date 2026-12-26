import Bounds.RidoutGap
import Bounds.ProgressionBasic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! From a two-base gap estimate to uniform separation along an unbounded
sequence of progression scales. -/

namespace Bounds.Ridout
open Real Filter

private theorem cast_dist (X Y : ℕ) :
    |(X:ℝ) - Y| = Nat.dist X Y := by
  rcases le_total X Y with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)),
      ←Nat.cast_sub h]
    simp [Nat.dist,Nat.sub_eq_zero_of_le h]
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)),←Nat.cast_sub h]
  simp [Nat.dist,Nat.sub_eq_zero_of_le h]

private theorem log_upper {x C m : ℕ} (hx : 0 < x) (hu : x ≤ 2^(C*m)) :
    log x ≤ C * (m:ℝ) := by
  have hp : 0 < (x:ℝ) := by exact_mod_cast hx
  refine (log_le_log hp (by exact_mod_cast hu : (x:ℝ) ≤ 2^(C*m))).trans ?_
  rw [Real.log_pow,Nat.cast_mul]
  apply mul_le_of_le_one_right (by positivity)
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem error_bound {m q b u : ℕ} (hq : q ≤ 2^(4*m))
    (hu : u*2^(10*m) ≤ 2^b) : exp m * q * (u:ℝ) ≤ 2^b := by
  have he : exp (m:ℝ) ≤ 2^(2*m) := by
    rw [pow_mul,←show exp 1 ^ m = exp (m:ℝ) by rw [←exp_nat_mul,mul_one]]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) _
  calc
    _ ≤ (2:ℝ)^(2*m)*q*u := by gcongr
    _ ≤ _ := by
      norm_cast
      calc
        _ ≤ 2^(2*m)*2^(4*m)*u := by gcongr
        _ ≤ _ := by
          rw [←pow_add,Nat.mul_comm]
          exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
            (by decide : 0 < 2) (by omega))).trans hu

theorem separate {C m : ℕ} (hm : 0 < m) (hg : Gap 3 2 (80*C+5) m) :
    Progression.Separate (40*m) (C*(40*m)) := by
  intro a b p q ha hb hb' hp hq hq'
  by_contra! h
  rw [show 40*m/4 = 10*m by omega] at h
  rw [show 40*m/10 = 4*m by omega] at hq'
  let X := q*3^a
  let Y := p*2^b
  have hx : 0 < X := by unfold X; positivity
  have hy : 0 < Y := by unfold Y; positivity
  have hne : X ≠ Y := by
    intro he
    have hcop : Nat.Coprime (2^b) (3^a) :=
      ((by decide : Nat.Coprime 2 3).pow_left b).pow_right a
    have hd : 2^b ∣ X := by rw [he]; exact dvd_mul_left _ _
    have hle := Nat.le_of_dvd hq (hcop.dvd_of_dvd_mul_right hd)
    exact (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (show 4*m < b by omega)).not_ge
      (hle.trans hq')
  have hx' : X ≤ 2^((80*C+4)*m) := by
    calc
      X ≤ 2^(4*m) * (2^2)^a := Nat.mul_le_mul hq' (Nat.pow_le_pow_left (by decide) a)
      _ ≤ _ := by
        rw [←pow_mul,←pow_add]
        exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hy' : Y ≤ 2^((80*C+5)*m) := by
    have he : Y ≤ X + Nat.dist X Y := by unfold Nat.dist; omega
    have hd : Nat.dist X Y ≤ 2^b :=
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))).trans h
    calc
      _ ≤ 2^((80*C+4)*m) + 2^((80*C+4)*m) :=
        he.trans (Nat.add_le_add hx' (hd.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))))
      _ ≤ _ := by
        rw [←mul_two, ←pow_succ]
        exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hl := hg X Y a b hx hy hne (dvd_mul_left _ _) (dvd_mul_left _ _)
    (log_upper hx (hx'.trans (Nat.pow_le_pow_right (by decide) (by nlinarith)))) (log_upper hy hy')
  rw [cast_dist] at hl
  norm_num only [Nat.cast_ofNat] at hl
  apply hl.not_ge
  calc
    exp (m:ℝ) * X * (Nat.dist X Y:ℝ) =
        3^a * (exp (m:ℝ) * q * (Nat.dist X Y:ℝ)) := by
      unfold X
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (error_bound hq' h) (by positivity)

theorem separate_of_gap (h : ∀ C : ℕ, ∃ᶠ M : ℕ in atTop, Gap 3 2 C M) :
    ∀ C : ℕ, ∃ᶠ M : ℕ in atTop, Progression.Separate M (C*M) := by
  intro C
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨m,hm,hg⟩ := frequently_atTop.mp (h (80*C+5)) (N+1)
  exact ⟨40*m,by omega,separate (by omega) hg⟩

#print axioms separate_of_gap

end Bounds.Ridout
