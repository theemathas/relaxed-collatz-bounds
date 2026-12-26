import Bounds.CouplingPotential
import Bounds.CouplingBranch

/-! One-step inequalities for the tilted pair at positive gaps. -/
noncomputable section
namespace Bounds.Coupling
open Single (W W_step W_step_le W_shift)
open Real

variable {q L : ℝ} {x y u v d b s : ℕ}

def reward (q L p : ℝ) := 1+(1-q)*(L+p)

def Bound (q L : ℝ) (b : ℕ) : Prop :=
  ∀ d x y s, s%2 ≠ 0 →
    pair q b d x y s ≤ (half q)^b * reward q L (pot d x y)

theorem pos_drift (hd : 0 < d) (hq : 0.999 ≤ q) (hu : q ≤ 1)
    (hy : y%2 = 0) (hv : v%2 = 1) (hx : x%2 ≠ u%2)
    (ha : amp d u v = amp d x y)
    (he : x%2 = y%2 →
      W d (move x) (move y) + W d (move u) (move v) + 2 = 2*W d x y) :
    pot (d+x%2) (move x) (move y) + q*pot (d+u%2-1) (move u) (move v) ≤
      (1+q)*pot d x y := by
  by_cases hi : x%2 = 0
  · have hi' : u%2 = 1 := by omega
    rw [hi,hi',Nat.add_zero,Nat.add_sub_cancel]
    apply V_match d hq hu (amp_nonneg ..) (amp_even hy (by omega))
    · rw [← ha]
      exact amp_odd hv (by omega)
    · exact_mod_cast (show W d (move x) (move y) ≤ W d x y from W_step_le hd (by omega))
    exact_mod_cast he (by omega)
  have hi' : u%2 = 0 := by omega
  cases d with
  | zero => omega
  | succ k =>
    rw [show x%2=1 by omega,hi',show k+1+0-1=k by omega]
    apply V_jump k hq hu (amp_nonneg ..) (amp_even hy (by omega))
    · rw [← ha]
      exact amp_odd hv (by omega)
    · simpa only [Nat.cast_add,Nat.cast_ofNat,add_assoc,
        show (2:ℝ)+4=6 by norm_num] using W_bound (k+2) (move x) (move y)
    · exact W_bound _ _ _
    · have := amp_nonneg k (move u) (move v)
      positivity
    · positivity

private theorem pos_two (hd : 0 < d) (hq : 0.999 ≤ q) (hu : q ≤ 1)
    (hy : y%2 = 0) (hv : v%2 = 1) (hx : x%2 ≠ u%2)
    (ha : amp d u v = amp d x y)
    (he : x%2 = y%2 →
      W d (move x) (move y) + W d (move u) (move v) + 2 = 2*W d x y)
    (hs : s%2 ≠ 0) (ih : Bound q L b) :
    joint q b (d+x%2) (y%2) (move x) (move y) s +
      joint q b (d+u%2) (v%2) (move u) (move v) s ≤
    2 * ((half q)^(b+1) * reward q L (pot d x y)) := by
  have hq₀ : 0 ≤ q := by linarith
  have h := pos_drift hd hq hu hy hv hx ha he
  have hw : reward q L (pot (d+x%2) (move x) (move y)) +
      q*reward q L (pot (d+u%2-1) (move u) (move v)) ≤
      (1+q)*reward q L (pot d x y) := by
    unfold reward
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu)]
  rw [hy,hv,joint_pair (d:=d+x%2) hq₀ (by omega),pow_zero,one_mul,pow_zero,one_mul,
    joint_pair (d:=d+u%2-1) hq₀ (by omega),pow_one]
  apply (add_le_add (ih _ _ _ _ hs) (mul_le_mul_of_nonneg_left (ih _ _ _ _ (odd hs 1)) hq₀)).trans
  rw [pow_succ]
  have hh := mul_le_mul_of_nonneg_left hw (pow_nonneg (half_pos hq₀).le b)
  unfold half at *
  linarith only [hh]

theorem one_step_pos (hd : 0 < d) (hq : 0.999 ≤ q) (hu : q ≤ 1) (hs : s%2 ≠ 0)
    (ih : Bound q L b) :
    pair q (b+1) d x y s ≤ (half q)^(b+1) * reward q L (pot d x y) := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [pair_succ]
  have hm := odd hs d
  by_cases hy : y%2 = 0
  · exact pos_two hd hq hu hy (by omega) (by omega) (amp_shift ..)
      (fun h => W_step hd h hs) hs ih
  have h : pot d (x+3^d*s) (y+s) = pot d x y := by rw [pot,pot,amp_shift,W_shift d x y s hd]
  rw [add_comm,←h]
  apply pos_two hd hq hu (by omega) (by omega) (by omega) (amp_shift ..).symm _ hs ih
  intro he
  rw [W_shift _ _ _ _ hd,add_comm (W d (move _) (move _))]
  exact W_step hd (by omega) hs

end Bounds.Coupling
