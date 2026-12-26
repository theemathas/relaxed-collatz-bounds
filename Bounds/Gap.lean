import Bounds.Potential

/-! A long comparison congruence forces small weight in its interior. -/

namespace Bounds.Offset
open RelaxedCollatz

/-- A deliberately coarse consequence of the quadratic bound. -/
def SquareCost (P : ℕ) := ∀ z : ℕ, 1 < z →
  ∃ i j, Runs z i j 1 ∧ j^2 ≤ P*z

theorem square_cost : ∃ P : ℕ, SquareCost P := by
  obtain ⟨C,h⟩ := quadratic_of_rules localRule loopRule replaceRule
  refine ⟨C^2*65536,?_⟩
  intro z hz
  obtain ⟨i,j,p,hb⟩ := h z hz
  have ht : (Nat.log 2 z)^4 ≤ 65536*z := by
    by_cases hl : 16 ≤ Nat.log 2 z
    · have h₁ := (log_four hl).trans (Nat.pow_log_le_self 2 (show z ≠ 0 by omega))
      omega
    · have h₁ := Nat.pow_le_pow_left (show Nat.log 2 z ≤ 16 by omega) 4
      omega
  refine ⟨i,j,p,?_⟩
  have h₂ := Nat.pow_le_pow_left (le_trans (Nat.le_add_left _ _) hb) 2
  rw [mul_pow,← pow_mul] at h₂
  rw [Nat.mul_assoc]
  exact h₂.trans (Nat.mul_le_mul_left _ ht)

theorem translate {x a b y : ℕ} (p : Runs x a b y) (t : ℕ) :
    Runs (x+2^b*t) a b (y+3^a*t) := by
  obtain ⟨c,hc,he⟩ := runs_iff_offset.mp p
  apply runs_iff_offset.mpr
  refine ⟨c,hc,?_⟩
  rw [Nat.mul_add,Nat.mul_add,← he]
  ring

theorem short_impossible {n H a b y z N P : ℕ} {M : ℚ}
    (hc : Ceiling n H M) (hcost : SquareCost P) (p : Runs n a b y)
    (hH : b+N ≤ H) (hl : M < ratio a b*z) (hz : z ≤ y) (hd : 2^N ∣ y-z) :
    N^2 ≤ P*z := by
  have h1 : 1 < z := by
    by_contra! h
    have he : (z:ℚ) ≤ 1 := by exact_mod_cast h
    linarith [hc a b y p (by omega),mul_le_mul_of_nonneg_left he (ratio_pos a b).le]
  obtain ⟨i,j,r,hj⟩ := hcost z h1
  by_cases h : N ≤ j
  · exact (Nat.pow_le_pow_left h 2).trans hj
  have hd' : 2^j ∣ y-z := (pow_dvd_pow 2 (by omega : j ≤ N)).trans hd
  obtain ⟨t,ht⟩ := hd'
  have walk := translate r t
  rw [← ht,Nat.add_sub_of_le hz] at walk
  have hbound := hc _ _ _ (p.append walk) (by omega)
  rw [ratio_append] at hbound
  have he := ratio_lower r (by omega)
  rw [Nat.cast_one,mul_one] at he
  linarith [mul_le_mul_of_nonneg_left he (ratio_pos a b).le]

theorem compare_exponent {a b q s : ℕ} (hs : s ≤ b)
    (hr : ratio a b ≤ ratio q s) : q ≤ a := by
  by_contra! h
  have h1 : ratio q s ≤ ratio q b := by
    unfold ratio
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (by positivity)
  have h2 : ratio q b < ratio a b := by
    unfold ratio
    exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (pow_lt_pow_right₀ (by norm_num) h)
  exact (hr.trans h1).not_gt h2

theorem comparison_integer {a b q t : ℕ} (ha : q ≤ a) (hb : b ≤ t) (w : ℕ) :
    ∃ c : ℕ, ratio a b*c = ratio q t*w ∧ 2^(t-b) ∣ c := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨2^j*(3^i*w),?_,by rw [Nat.add_sub_cancel_left]; exact dvd_mul_right _ _⟩
  unfold ratio
  push_cast
  rw [pow_add,pow_add]
  field_simp

/-- The candidate closest to the ceiling at an interior level has
weight O(L/N²) when N further halvings of precision and budget remain. -/
theorem interior {n H b q t w N P : ℕ} {M L : ℚ}
    (hc : Ceiling n H M) (hcost : SquareCost P) (hL : 2 ≤ L)
    (hN : b+N ≤ H) (ht : b+N ≤ t) (hr : M ≤ ratio q b)
    (lo : (n:ℚ) ≤ ratio q t*w) (hi : ratio q t*w ≤ n+5*L*M) :
    (N:ℚ)^2 * weight n H M L b ≤ 8*L*P := by
  have hm := hc.pos
  have hLP : (0:ℚ) ≤ 8*L*P := mul_nonneg (by linarith) (by positivity)
  rcases (weight_rep (n:=n) (H:=H) (M:=M) (L:=L) (b:=b)) with e|⟨a,⟨hb,y,p,h₁,h₂⟩,e⟩
  · rw [e,mul_zero]
    exact hLP
  have hcap := hc _ _ _ p hb.le
  have ha := compare_exponent (le_refl b) (hcap.trans hr)
  obtain ⟨c,he,hd⟩ := comparison_integer ha (by omega : b ≤ t) w
  unfold V at h₁ h₂
  have hr' := ratio_pos a b
  have hl : M < ratio a b*y - ratio a b*c := by
    linarith [mul_le_mul_of_nonneg_right hL hm.le]
  have hy : c ≤ y := by
    have : (c:ℚ) ≤ y := le_of_mul_le_mul_left (by linarith) hr'
    exact_mod_cast this
  have he' : ratio a b*(y-c:ℕ) = ratio a b*y - ratio a b*c := by
    rw [Nat.cast_sub hy,mul_sub]
  have hd' : 2^N ∣ y-(y-c) := by
    rw [Nat.sub_sub_self hy]
    exact (pow_dvd_pow 2 (by omega : N ≤ t-b)).trans hd
  have hsq := short_impossible hc hcost p hN (he'.symm ▸ hl) (Nat.sub_le _ _) hd'
  have hq : (N:ℚ)^2 ≤ P*(y-c:ℕ) := by exact_mod_cast hsq
  have hu : ratio a b*(y-c:ℕ) ≤ 8*L*M := by linarith
  rw [e,← mul_div_assoc,div_le_iff₀ hm]
  linarith [mul_le_mul_of_nonneg_right hq hr'.le,
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℚ) P)]

end Bounds.Offset
