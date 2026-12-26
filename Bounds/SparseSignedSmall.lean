import Bounds.SparseSignedSplit

/-! Linear-cost edge cases and the effect of one rescaling on bit length. -/

namespace Bounds.Signed

variable {c x y : ℤ} {a b L k : ℕ}

def Fits (L : ℕ) (x : ℤ) : Prop := x < 2^(L+1)

theorem Fits.mono (h : Fits L x) (hL : L ≤ k) : Fits k x := by
  unfold Fits at *
  exact h.trans_le (by exact_mod_cast Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (Nat.succ_le_succ hL))

theorem Fits.div (h : Fits L (c*x)) (hx : 0 < x) (hc : 1 ≤ c) : Fits L x :=
  lt_of_le_of_lt (le_mul_of_one_le_left hx.le hc) h

theorem Fits.grow (h : Fits L x) (k : ℕ) :
    2*x+k < 2^(L+(k+1)+1) := by
  have hk : (k:ℤ)+2 ≤ 2^(k+1) := by
    exact_mod_cast (show k+2 ≤ 2^(k+1) from Nat.lt_two_pow_self)
  have hp : (1:ℤ) ≤ 2^(L+1) := one_le_pow₀ (by norm_num)
  rw [show L+(k+1)+1 = k+1+(L+1) by omega,pow_add]
  unfold Fits at h
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hk (by positivity))
  linarith [mul_le_mul_of_nonneg_left hp (Int.natCast_nonneg k)]

theorem Fits.plus (h : Fits L x) (hx : 0 < x) (c : ℤ) :
    Fits (L+(c.natAbs+1)) (x+c) := by
  unfold Fits
  have := h.grow c.natAbs
  omega

theorem Fits.height (h : Fits L x) (hx : 0 < x) : Nat.log 2 x.toNat ≤ L := by
  apply Nat.le_of_lt_succ
  apply Nat.log_lt_of_lt_pow (by omega)
  suffices (x.toNat:ℤ) < 2^(L+1) by exact_mod_cast this
  rw [Int.toNat_of_nonneg hx.le]
  exact h

theorem down_size (p : Counted c x 0 b y) (hx : Fits L x) :
    b ≤ L ∧ y ≤ x := by
  have h := p.down_only rfl
  have hy := p.path.finish
  have he : y ≤ x := by
    rw [h]
    exact le_mul_of_one_le_left hy.le (one_le_pow₀ (by norm_num))
  have hb : (2:ℤ)^b ≤ x := by
    rw [h]
    exact le_mul_of_one_le_right (by positivity) (by omega)
  have ht : (2:ℕ)^b < 2^(L+1) := by exact_mod_cast hb.trans_lt (show x < 2^(L+1) from hx)
  exact ⟨Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ht),he⟩

theorem up_size (p : Counted c x a 0 y) (hy : Fits L y) :
    Fits (L+(c.natAbs+1)) x ∧
      ∃ i, Counted c x i 0 y ∧ i ≤ L+(c.natAbs+1) := by
  have hx := p.path.start
  have hy' := p.path.finish
  have hg := hy.grow c.natAbs
  have he := p.up_only rfl
  constructor
  · unfold Fits
    by_cases h : 2*x+c ≤ 0
    · omega
    · have : 2*x+c ≤ 2*y+c := by
        rw [he]
        exact le_mul_of_one_le_left (by omega) (one_le_pow₀ (by norm_num))
      omega
  by_cases h : 2*x+c = 0
  · rw [h,mul_zero] at he
    exact ⟨0,by rw [show y = x by omega]; exact .nil hx,by omega⟩
  · refine ⟨a,p,?_⟩
    have habs : (2:ℤ)^a ≤ |2*y+c| := by
      rw [he,abs_mul,abs_of_pos (by positivity : (0:ℤ) < 3^a)]
      have hle : (2:ℤ)^a ≤ 3^a := by exact_mod_cast Nat.pow_le_pow_left (by decide : 2≤3) a
      have hp := abs_pos.mpr h
      exact hle.trans (le_mul_of_one_le_right (by positivity) (by omega))
    have hlt : |2*y+c| < 2^(L+(c.natAbs+1)+1) := abs_lt.mpr ⟨by omega,by omega⟩
    have h₂ : (2:ℕ)^a < 2^(L+(c.natAbs+1)+1) := by exact_mod_cast habs.trans_lt hlt
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h₂)

/-- For c=0 every path has at most L operations of each kind. -/
theorem zero_size (p : Counted 0 x a b y) (hx : Fits L x) (hy : Fits L y) :
    a ≤ L ∧ b ≤ L := by
  have h := p.congruent
  rw [zero_dvd_iff,sub_eq_zero] at h
  have xpos := p.path.start
  have ypos := p.path.finish
  have he : 2^b*y.toNat = 3^a*x.toNat := by
    suffices (2:ℤ)^b*y.toNat = 3^a*x.toNat by exact_mod_cast this
    rw [Int.toNat_of_nonneg xpos.le,Int.toNat_of_nonneg ypos.le]
    exact h
  have hc : Nat.Coprime (2^b) (3^a) := ((by decide : Nat.Coprime 2 3).pow_left b).pow_right a
  have ha : 3^a ∣ y.toNat := hc.symm.dvd_of_dvd_mul_left (by rw [he]; exact dvd_mul_right ..)
  have hb : 2^b ∣ x.toNat := hc.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_right ..)
  constructor
  · have h₂ := (Nat.pow_le_pow_left (by decide : 2≤3) a).trans (Nat.le_of_dvd (by omega) ha)
    exact (Nat.le_log_of_pow_le (by decide : 1<2) h₂).trans (hy.height ypos)
  · exact (Nat.le_log_of_pow_le (by decide : 1<2) (Nat.le_of_dvd (by omega) hb)).trans
      (hx.height xpos)

end Bounds.Signed
