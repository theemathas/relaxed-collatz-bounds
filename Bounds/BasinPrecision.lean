import Bounds.BasinPhase
import Bounds.EntropyLog

/-! Effective phase matching from the explicit lower bound on
linear forms in log 2 and log 3. The qualitative density theorem
does not require a bound of this kind. -/
noncomputable section
namespace Bounds.Basin
open Real

private theorem turns_le {a b L v : ℕ} (hb : b < a) (ha : a ≤ 2^L)
    (hv : 234*L + 1500000 ≤ v) : turns a b ≤ 2^v := by
  have hh : 1 < |a*drift-b*log 2| * 2^v := by
    have h := Entropy.Logs.log_bound (a:=2*a-b) (by omega : a<2*a-b)
      (by omega) ha hv
    rw [Nat.cast_sub (by omega)] at h
    push_cast at h
    rw [←abs_neg]
    unfold drift
    convert h using 3
    ring
  have hp : 0 < |a*drift-b*log 2| :=
    pos_of_mul_pos_left (zero_lt_one.trans hh) (by positivity)
  have ht : log 2 / |a*drift-b*log 2| ≤ 2^v := by
    rw [div_le_iff₀ hp]
    linarith only [hh,log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hu := (Nat.floor_le (div_nonneg two_pos.le hp.le)).trans ht
  unfold turns
  exact_mod_cast hu

private theorem precision {m : ℕ} {H : ℝ} (hH : 1/(2:ℝ)^m ≤ H) :
    Matched (2^(235*(m+7)+1500002)) (H/100) := by
  let L := m+7
  let v := 234*L+1500000
  have hn : 3 ≤ 2^L := le_trans (by decide : 3 ≤ 2^2)
    (Nat.pow_le_pow_right (by decide) (by unfold L;omega))
  obtain ⟨a,b,hb,ha,hle⟩ := phase_fraction hn
  have hle' : |a*drift-b*log 2| ≤ H/100 := by
    apply hle.trans
    have h₀ : 1/(2:ℝ)^L ≤ H/100 := by
      unfold L
      rw [pow_add,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [(div_le_iff₀ (by positivity)).mp hH]
    push_cast
    exact (one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right zero_le_one)).trans h₀
  apply phase_from (Nat.zero_lt_of_lt hb) hle'
  have ht : turns a b ≤ 2^v := turns_le hb ha le_rfl
  have h₁ := Nat.mul_le_mul ht ha
  have h₂ := Nat.mul_le_mul ht (hb.le.trans ha)
  have h₃ : 1 ≤ 2^v*2^L := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by decide)) (one_le_pow₀ (by decide))
  have he : 235*(m+7)+1500002=v+L+2 := by unfold v L;omega
  rw [he,pow_add,pow_add]
  omega

def contraction : ℝ := 1-1/2000

theorem contraction_pos : 0 < contraction := by unfold contraction; norm_num
theorem contraction_le : contraction ≤ 1 := by unfold contraction; norm_num

theorem rough (k : ℕ) : 1/(2:ℝ)^k ≤ contraction^k := by
  rw [←one_div_pow]
  exact pow_le_pow_left₀ (by norm_num) (by unfold contraction; norm_num) k

private theorem grouped (k : ℕ) : 1/(2:ℝ)^(k/100+1) ≤ contraction^k := by
  have hh : 1/2 ≤ contraction^100 := by
    have hm := one_add_mul_le_pow (a:=-(1/2000:ℝ)) (by norm_num) 100
    rw [←sub_eq_add_neg] at hm
    unfold contraction
    apply le_trans _ hm
    norm_num
  rw [←one_div_pow]
  apply le_trans (pow_le_pow_left₀ (by norm_num) hh _)
  rw [←pow_mul]
  exact pow_le_pow_of_le_one contraction_pos.le contraction_le (by omega)

theorem precision_for (k : ℕ) :
    Matched (2^(235*(k/100+1+7)+1500002)) (contraction^k/100) :=
  precision (grouped k)

end Bounds.Basin
