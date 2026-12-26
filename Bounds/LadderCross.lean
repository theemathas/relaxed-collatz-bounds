import Bounds.LadderPolynomial
import Mathlib.Data.Nat.Find

/-!
# Locate a window across the natural scale of the first nonzero term

The initial order of vanishing only needs a lower bound. The
position of the window is chosen *after* the actual first nonzero
moment is known. This removes a restriction on the number of
remaining free coefficients.
-/

namespace Bounds.Ladder
open Finset

def level (m : ℕ) (T r : ℚ) (j : ℕ) : ℚ :=
  T * (r-1)^m / ((r-1)/r)^j

theorem level_pos {T r : ℚ} (hT : 0 < T) (hr : 1 < r) (m j : ℕ) :
    0 < level m T r j := by
  unfold level
  have hr' : 0 < r := by linarith
  have h₁ := sub_pos.mpr hr
  positivity

private theorem level_mono {m : ℕ} {T r : ℚ} (hT : 0 < T) (hr : 1 < r) :
    Monotone (level m T r) := by
  intro i j hij
  have hr' : 0 < r := by linarith
  have h₁ := sub_pos.mpr hr
  have h₂ : (r-1)/r ≤ 1 := (div_le_iff₀ hr').mpr (by linarith)
  unfold level
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_of_le_one (by positivity) h₂ hij)

private theorem level_step {m h : ℕ} {T r : ℚ}
    (hT : 0 < T) (hr : 1 < r) (hl : 1 ≤ 2^(h+2)*((r-1)/r)) (i d : ℕ) :
    level m T r (i+d) ≤ 2^((h+2)*d) * level m T r i := by
  have hr' : 0 < r := by linarith
  have h₁ := sub_pos.mpr hr
  have hg : 0 < (r-1)/r := by positivity
  have he : level m T r (i+d) * ((r-1)/r)^d = level m T r i := by
    rw [level,level,pow_add]
    field_simp
  calc
    _ ≤ (2^(h+2)*((r-1)/r))^d * level m T r (i+d) :=
      le_mul_of_one_le_left (level_pos hT hr _ _).le (one_le_pow₀ hl)
    _ = _ := by rw [mul_pow, mul_assoc, mul_comm _ (level _ _ _ _), he,pow_mul]

theorem level_window {m h L R : ℕ} {T r : ℚ}
    (hh : 1000000 ≤ h) (hh' : h ≤ R) (hm : 2*L ≤ h*m)
    (hL : 1000000*R ≤ L)
    (hr : 1 < r) (hr' : 2^h*(r-1) ≤ 1) (hl : 1 ≤ 2^(h+2)*((r-1)/r))
    (hT : |T| ≤ 2^(2*L)) (hT' : 2^(L/2) ≤ T) :
    ∃ k e : ℕ, k+e < m ∧ 2800*R ≤ h*e ∧
      ∀ j, k ≤ j → j ≤ k+e →
      2^(1600*R) < level m T r j ∧ level m T r j ≤ 2^(4600*R) := by
  have hTp : 0 < T := lt_of_lt_of_le (by positivity) hT'
  have hrp : 0 < r := by linarith
  have h₁ := sub_pos.mpr hr
  have h0 : level m T r 0 ≤ 1 := by
    rw [level,pow_zero,div_one]
    calc
      _ ≤ 2^(h*m) * (r-1)^m := mul_le_mul_of_nonneg_right
        ((le_abs_self T).trans (hT.trans (pow_le_pow_right₀ (by norm_num) hm))) (by positivity)
      _ ≤ 1 := by rw [pow_mul,← mul_pow]; exact pow_le_one₀ (by positivity) hr'
  have hm' : 2^(4600*R) < level m T r m := by
    have he : level m T r m = T*r^m := by
      rw [level,div_pow]
      field_simp
    rw [he]
    exact (pow_lt_pow_right₀ (by norm_num) (by omega : 4600*R < L/2)).trans_le
      (hT'.trans (le_mul_of_one_le_right hTp.le (one_le_pow₀ hr.le)))
  have hx : ∃ k, 2^(1600*R) < level m T r k :=
    ⟨m,(pow_le_pow_right₀ (by norm_num) (by omega)).trans_lt hm'⟩
  let k := Nat.find hx
  have hk : 2^(1600*R) < level m T r k := Nat.find_spec hx
  have hkp : 0 < k := by
    by_contra! h'
    rw [show k=0 by omega] at hk
    exact (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2)).not_gt (hk.trans_le h0)
  have hk0 : level m T r (k-1) ≤ 2^(1600*R) :=
    le_of_not_gt (Nat.find_min hx (show k-1 < k by omega))
  let e := 2800*R/h+1
  have he : 2800*R ≤ h*e := (Nat.lt_mul_div_succ _ (by omega : 0 < h)).le
  have he' : h*e ≤ 2801*R := by
    unfold e
    rw [Nat.mul_succ]
    have := Nat.mul_div_le (2800*R) h
    omega
  have he'' : (h+2)*(e+1) ≤ 3000*R := by
    have := (Nat.mul_le_mul_right e hh).trans he'
    rw [Nat.mul_succ, add_mul]
    omega
  have hk' : level m T r (k+e) ≤ 2^(4600*R) := by
    rw [show k+e=k-1+(e+1) by omega]
    refine (level_step hTp hr hl _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left hk0 (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨k,e,?_,he,fun _ hj hj' =>
    ⟨hk.trans_le (level_mono hTp hr hj),(level_mono hTp hr hj').trans hk'⟩⟩
  exact lt_of_not_ge (fun hle => hm'.not_ge ((level_mono hTp hr hle).trans hk'))

end Bounds.Ladder
