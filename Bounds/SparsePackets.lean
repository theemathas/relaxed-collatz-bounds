import Bounds.SparseExpansion
import Bounds.Growth

/-!
One local word or local shadow contributes a single term, even after
multiplication by the running ratio R. In both cases the coefficient
is an integer bounded by 3 times 3^200, and the new ratio is R / 3^i.
We also record how to subtract a small multiple of a bounded ratio.
-/

namespace Bounds.Sparse
open RelaxedCollatz

def cap : ℕ := 256 * 3^200

theorem cap_ge : 256 ≤ cap := Nat.le_mul_of_pos_right _ (by positivity)
theorem cap_pos : 0 < cap := Nat.lt_of_lt_of_le (by decide) cap_ge
theorem cap_ge_q : (256:ℚ) ≤ cap := by exact_mod_cast cap_ge

theorem ratio_zero : ratio 0 0 = 1 := by simp [ratio]

theorem ratio_hi (i j : ℕ) : ratio i j ≤ 2^j := by
  unfold ratio
  exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))

theorem offset_nonneg {x a b y : ℕ} (p : Runs x a b y) (hx : 0 < x) :
    (x:ℚ) ≤ ratio a b*y := by
  rw [ratio,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast (product_bounds p hx).1

theorem ratio_counts {a b : ℕ} (hr : 1 ≤ ratio a b) : a ≤ b := by
  rw [ratio,le_div_iff₀ (by positivity),one_mul] at hr
  have h : 3^a ≤ 2^b := by exact_mod_cast hr
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left (by decide : 2≤3) a).trans h)

theorem cap_pow {i : ℕ} (hi : i ≤ 200) : (256:ℚ)*3^i ≤ cap := by
  exact_mod_cast Nat.mul_le_mul_left 256 (Nat.pow_le_pow_right (by decide : 0 < 3) hi)

theorem cap_dyad {j : ℕ} (hj : j ≤ 200) : (256:ℚ)*2^j ≤ cap := by
  apply le_trans _ (cap_pow hj)
  exact_mod_cast Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (by decide : 2 ≤ 3) j)

theorem cap_short {i j : ℕ} (hij : i+j ≤ 200) : 2*ratio i j ≤ cap := by
  linarith [ratio_hi i j,ratio_pos i j,cap_dyad (show j ≤ 200 by omega)]

/-- Given integrality after multiplication by 3^i, the offset becomes
a single term at (a+i,b). The coefficient is u - 3^i*y. -/
theorem packet {a b i y u : ℕ} {e : ℚ}
    (hi : i ≤ 200) (he : (3:ℚ)^i*(y+e) = u) (hl : 0 ≤ e) (hu : 3^i*e ≤ cap)
    (lo : 1/128 ≤ ratio a b) (up : ratio a b ≤ 2) :
    Expansion 1 cap (a+b+200) (ratio a b*e) := by
  have h3 : (1:ℚ) ≤ 3^i := one_le_pow₀ (by norm_num)
  have hle : 3^i*y ≤ u := by
    suffices (3:ℚ)^i*y ≤ u by exact_mod_cast this
    linarith [mul_nonneg (show (0:ℚ) ≤ 3^i by positivity) hl]
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hle
  push_cast at he
  have hc : (3:ℚ)^i * e = c := by linarith
  rw [hc] at hu
  have hc' : c ≤ cap := by exact_mod_cast hu
  have hr : ratio (a+i) b = ratio a b / 3^i := by
    unfold ratio
    rw [pow_add]
    field_simp
  have eq : ratio a b*e = ((c:ℤ):ℚ)*ratio (a+i) b := by
    rw [hr,Int.cast_natCast,← hc]
    field_simp
  rw [eq]
  refine Expansion.term _ _ _ hc' (by omega) ?_ ?_
  · rw [hr,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℚ) cap),cap_pow hi]
  · rw [hr]
    exact (div_le_self (ratio_pos a b).le h3).trans (by linarith [cap_ge_q])

theorem short_term {a b i j y z : ℕ} (hij : i+j ≤ 200)
    (hl : (y:ℚ) ≤ ratio i j*z) (hu : ratio i j*z ≤ y+3*(ratio i j-1))
    (lo : 1/128 ≤ ratio a b) (up : ratio a b ≤ 2) :
    Expansion 1 cap (a+b+200) (ratio a b*(ratio i j*z-y)) := by
  have hr : (3:ℚ)^i*ratio i j = 2^j := by unfold ratio; field_simp
  refine packet (i:=i) (y:=y) (u:=2^j*z) (by omega) ?_ (by linarith) ?_ lo up
  · push_cast
    rw [add_sub_cancel,← mul_assoc,hr]
  · have h := mul_le_mul_of_nonneg_left hu (show (0:ℚ) ≤ 3^i by positivity)
    have h3 : (0:ℚ) ≤ 3^i := by positivity
    have h2 : (0:ℚ) ≤ 2^j := by positivity
    linarith [cap_dyad (show j ≤ 200 by omega)]

theorem shadow_term {a b i j y : ℕ} {e : ℚ} (p : Shadow y i j e)
    (lo : 1/128 ≤ ratio a b) (up : ratio a b ≤ 2) :
    Expansion 1 cap (a+b+200) (ratio a b*e) := by
  obtain ⟨hij,hl,hu,_,w,hw⟩ := p
  refine packet (i:=i) (y:=y) (u:=2^j*2^26*w) (by omega) ?_ (by linarith) ?_ lo up
  · rw [hw]
    unfold ratio
    push_cast
    field_simp
    ring
  · have h3 : (0:ℚ) ≤ 3^i := by positivity
    linarith [mul_le_mul_of_nonneg_left hu h3,cap_pow (show i ≤ 200 by omega)]

theorem neg_term {a b v : ℕ} (hv : v ≤ 256)
    (hl : 1/256 ≤ ratio a b) (hu : ratio a b ≤ cap) :
    Expansion 1 cap (a+b) (-(ratio a b*v)) := by
  have he : -(ratio a b*v) = ((-(v:ℤ)):ℚ)*ratio a b := by push_cast; ring
  rw [he]
  refine Expansion.term _ _ _ ?_ le_rfl ?_ hu
  · rw [Int.natAbs_neg]
    exact hv.trans cap_ge
  · linarith [mul_le_mul_of_nonneg_right cap_ge_q (ratio_pos a b).le]

/-- The final halving in a lifted loop contributes -R/2. The counts in
a ready state ensure at least one halving, so no denominator is needed. -/
theorem half_term {a b : ℕ} (ha : 12 ≤ a)
    (hl : 1/128 ≤ ratio a b) (hu : ratio a b ≤ 5) :
    Expansion 1 cap (a+b) (-(ratio a b/2)) := by
  have hb : 1 ≤ b := by
    by_contra! h
    rw [show b = 0 by omega,ratio,pow_zero,le_div_iff₀ (by positivity)] at hl
    have h3 : (3:ℚ)^12 ≤ 3^a := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0<3) ha
    linarith
  have he : ratio a (b-1) = ratio a b/2 := by
    rw [show ratio a b = ratio a (b-1)*2 by
          rw [show (2:ℚ) = ratio 0 1 by norm_num [ratio],← ratio_append]
          rw [Nat.add_zero,Nat.sub_add_cancel hb]]
    ring
  have p := neg_term (a:=a) (b:=b-1) (v:=1) (by decide)
    (by linarith) (by linarith [cap_ge_q])
  rw [Nat.cast_one,mul_one,he] at p
  exact p.mono le_rfl (by omega)

end Bounds.Sparse
