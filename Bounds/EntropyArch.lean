import Bounds.EntropyArchRectangle

/-! An elementary effective real separation bound for powers of two
and three, with no input from an irrationality measure. -/

namespace Bounds.Entropy.Arch

variable {a b L v : ℕ}

private lemma unit_gap (hb : 0 < b) : 1 ≤ |(2:ℝ)^a - 3^b| := by
  have hn : (2:ℤ)^a - 3^b ≠ 0 := by
    intro he
    have hq : (2:ℕ)^a = 3^b := by exact_mod_cast sub_eq_zero.mp he
    have hc := ((show Nat.Coprime 2 3 by decide).pow_left a).pow_right b
    rw [hq,Nat.coprime_self] at hc
    exact (Nat.one_lt_pow hb.ne' (show 1 < 3 by decide)).ne hc.symm
  exact_mod_cast Int.one_le_abs hn

private lemma large (ha : 2*b ≤ a) (hb : 0 < b) (hv : 2 ≤ v)
    (h : |(2:ℝ)^a - 3^b| * 2^v ≤ 3^b) : False := by
  have hp : (4:ℝ) ≤ 2^v :=
    (show (4:ℝ) ≤ 2^2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hv)
  have hq : (4:ℝ)^b ≤ 2^a := by
    rw [show (4:ℝ) = 2^2 by norm_num, ←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) ha
  have h₀ : (3:ℝ)^b*4 ≤ (4:ℝ)^b*3 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    rw [pow_succ,pow_succ]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) (by norm_num : (3:ℝ)≤4) n]
  linarith only [h,h₀,hq,mul_le_mul_of_nonneg_left hp (abs_nonneg ((2:ℝ)^a-3^b)),
    le_abs_self ((2:ℝ)^a-3^b),show (0:ℝ) < 3^b by positivity]

private lemma primitive (h : a.Coprime b) (hb : 0 < b) (hL : b ≤ 2^L)
    (hv : 10^15*(L+1)^2 ≤ v)
    (hd : |(2:ℝ)^a - 3^b| * 2^v ≤ 3^b) : False := by
  let M := 512*(L+1)
  let I := 2048*M
  have h₀ : 2*I < v := by
    unfold I M
    nlinarith only [hv,Nat.zero_le (L^2),Nat.zero_le L]
  have hs : I ≤ b := by
    by_contra! hh
    have hm : (3:ℝ)^b < 2^v := by
      refine lt_of_le_of_lt ?_ (pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2)
        (show 2*b < v by omega))
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    exact hm.not_ge ((le_mul_of_one_le_left (by positivity) (unit_gap hb)).trans hd)
  have ha : a ≤ 2*b := by
    by_contra! hh
    exact large hh.le hb (by omega) hd
  have hprec : 50*M*(8192*I) ≤ v := by
    unfold I M
    nlinarith only [hv,Nat.zero_le (L^2),Nat.zero_le L]
  exact rectangle h ha hL rfl rfl hs hprec hd

/-- If b ∈ [1,2^L], powers of 2 approximate 3^b with fewer
than 10^15 (L+1)^2 bits of relative precision. -/
theorem bound (hb : 0 < b) (hL : b ≤ 2^L) (hv : 10^15*(L+1)^2 ≤ v) (a : ℕ) :
    (3:ℝ)^b < |(2:ℝ)^a - 3^b| * 2^v := by
  by_contra! h
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hb
  have hb' := Nat.div_pos (Nat.gcd_le_right a hb) hg
  apply primitive (Nat.coprime_div_gcd_div_gcd hg) hb' ((Nat.div_le_self b g).trans hL) hv
  apply close_root (by positivity) (by positivity) hg (by positivity)
  rw [←pow_mul,←pow_mul,Nat.div_mul_cancel (Nat.gcd_dvd_left a b),
    Nat.div_mul_cancel (Nat.gcd_dvd_right a b)]
  exact h

end Bounds.Entropy.Arch
