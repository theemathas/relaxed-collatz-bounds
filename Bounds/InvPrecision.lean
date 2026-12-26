import Bounds.InvCover

/-! Turn excess ternary precision into an exact trit valuation, then
choose b = ceil(log₂ 3^k). This also carries the operation budgets. -/

namespace Bounds.Inverse
open RelaxedCollatz

theorem factor3 (w : ℕ) (hw : 0 < w) :
    ∃ l t : ℕ, t%3 ≠ 0 ∧ w = 3^l*t := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases h : w%3 = 0
    · obtain ⟨l,t,ht,he⟩ := ih (w/3) (by omega) (by omega)
      exact ⟨l+1,t,ht,by rw [pow_succ',mul_assoc,← he]; omega⟩
    · exact ⟨0,w,h,by simp⟩

theorem unit_mul {w : ℕ} (hw : w%3 ≠ 0) (s : ℕ) : (2^s*w)%3 ≠ 0 := by
  intro h
  rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h) with hp | hp
  · exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hp)
  · exact hw (Nat.mod_eq_zero_of_dvd hp)

theorem exact_val {y s : ℕ} {d : ℚ} (hy : limit ≤ y) (hd : d ≤ 481/100)
    (h : Near y s d 4) :
    ∃ k w : ℕ, w%3 ≠ 0 ∧ ratio k s ≤ 4/531441 ∧ ratio k s*(y-d) = w := by
  obtain ⟨k,w,hr,he⟩ := h
  have hw : 0 < w := by
    have hy' : (10:ℚ) ≤ y := by
      exact_mod_cast (show 10 ≤ y by unfold limit at hy; omega)
    have hw' : (0:ℚ) < w := by
      rw [← he]
      exact mul_pos (ratio_pos _ _) (by linarith)
    exact_mod_cast hw'
  obtain ⟨l,t,ht,hwt⟩ := factor3 w hw
  refine ⟨k+l,t,ht,?_,?_⟩
  · have hrat : ratio (k+l) s = ratio l 0 * ratio k s := by
      rw [← ratio_append,Nat.zero_add,Nat.add_comm]
    rw [hrat]
    suffices ratio l 0 ≤ 1 from (mul_le_of_le_one_left (ratio_pos k s).le this).trans hr
    unfold ratio
    rw [div_le_iff₀ (by positivity)]
    simpa using (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 3) (n:=l))
  · rw [hwt] at he
    push_cast at he
    apply mul_left_cancel₀ (by positivity : (3:ℚ)^l ≠ 0)
    rw [← he]
    unfold ratio
    rw [pow_add]
    field_simp

theorem normalize {y s : ℕ} {d : ℚ} (hy : limit ≤ y) (hl : 1/2 ≤ d)
    (hd : d ≤ 481/100) (h : Near y s d 4) :
    ∃ k b w : ℕ, 11 ≤ k ∧ s+16 ≤ b ∧ k+b+20 ≤ cost y s ∧
      1 ≤ ratio k b ∧ ratio k b ≤ 2 ∧ w%3 ≠ 0 ∧ ratio k s*(y-d) = w := by
  obtain ⟨k,w,hw,hr,he⟩ := exact_val hy hd h
  have hkw : 531441*2^s ≤ 4*3^k := by
    suffices (531441:ℚ)*2^s ≤ 4*3^k by exact_mod_cast this
    unfold ratio at hr
    field_simp at hr
    linarith
  have hk : 11 ≤ k := by
    by_contra! hn
    have h1 := Nat.pow_le_pow_right (by decide : 0<3) (show k≤10 by omega)
    have hp : 1 ≤ 2^s := Nat.one_le_pow _ _ (by decide)
    omega
  have hk' : k ≤ s + Nat.log 2 y := by
    have hw' : (1:ℚ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
    have hlo : 3^k ≤ 2^s*y := by
      have htl : (1:ℚ) ≤ ratio k s*y := by
        linarith [mul_nonneg (ratio_pos k s).le (show 0 ≤ d by linarith)]
      unfold ratio at htl
      field_simp at htl
      exact_mod_cast htl
    have h2 := Nat.pow_le_pow_left (by decide : 2≤3) k
    have h3 := Nat.mul_lt_mul_of_pos_left
      (Nat.lt_pow_succ_log_self (by decide : 1<2) y)
      (by positivity : 0<2^s)
    rw [← pow_add] at h3
    exact Nat.le_of_lt_succ (by
      rw [← Nat.add_succ]
      exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ((h2.trans hlo).trans_lt h3))
  let b := Nat.clog 2 (3^k)
  have hb : 3^k ≤ 2^b := Nat.le_pow_clog (by decide) _
  have hb' : b ≤ 2*k := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) k
  have hlow : s+16 ≤ b := by
    refine (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ?_
    rw [pow_add]
    omega
  refine ⟨k,b,w,hk,hlow,by unfold cost; omega,?_,?_,hw,he⟩
  · unfold ratio
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hb
  · have hp : 1 < 3^k := by exact Nat.one_lt_pow (by omega) (by decide)
    have ht : 2^(b-1) < 3^k := Nat.pow_pred_clog_lt_self (by decide) hp
    have ht' : 2^b ≤ 2*3^k := by
      rw [show b = (b-1)+1 by omega,pow_succ']
      omega
    unfold ratio
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast ht'

end Bounds.Inverse
