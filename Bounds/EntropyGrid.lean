import Bounds.EntropyGridRelation
import Bounds.EntropyPadic

/-! Forbid near-integer geometric strings when the denominator is a
power of 2, the numerator a comparable power of 3, and the errors
are small enough to admit a short elimination. -/

namespace Bounds.Entropy.Grid
open Finset

variable {R A X h v t d L H : ℕ} {W : ℕ → ℤ} {r T : ℚ}
  {a : Fin (d+1) → ℤ} {l : Fin (d+1)}

private def numerator (a : Fin (d+1) → ℤ) (v t : ℕ) (l : Fin (d+1)) : ℤ :=
  ∑ i, a i * 3^(t*i.val) * 2^(v*(l.val-i.val))

private lemma congruent (hl : ∀ i, a i ≠ 0 → i.val ≤ l.val) :
    (2:ℤ)^v ∣ a l * 3^(t*l.val) - numerator a v t l := by
  rw [numerator,← sum_erase_add _ _ (mem_univ l),Nat.sub_self,
    Nat.mul_zero,pow_zero,mul_one,sub_add_cancel_right]
  apply dvd_neg.mpr
  apply dvd_sum
  intro i hi
  by_cases h : a i = 0
  · simp [h]
  have hne := (mem_erase.mp hi).1
  have hlt := lt_of_le_of_ne (hl i h) (fun he => hne (Fin.ext he))
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.le_mul_of_pos_right _ (by omega))) _

private lemma represent (hr : r = (3:ℚ)^t/2^v)
    (hl : ∀ i, a i ≠ 0 → i.val ≤ l.val) :
    (numerator a v t l:ℚ) = 2^(v*l.val)*∑ i, (a i:ℚ)*r^i.val := by
  rw [numerator,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : a i = 0
  · simp [hi]
  push_cast
  have h : (2:ℚ)^(v*l.val) = 2^(v*i.val)*2^(v*(l.val-i.val)) := by
    rw [← pow_add,← Nat.mul_add,Nat.add_sub_of_le (hl i hi)]
  rw [h,hr,div_pow,← pow_mul,← pow_mul]
  field_simp

private lemma numerator_size (hr : r = (3:ℚ)^t/2^v)
    (ht : 2^X ≤ |T|)
    (hw : ∀ i ≤ 2*d, |(2:ℚ)^v*W i - T*r^i| ≤ 2^h)
    (hd : d+1 ≤ 2^R) (ha : ∀ i, (a i).natAbs ≤ 2^A)
    (he : (∑ i, a i * W i.val) = 0)
    (hl : ∀ i, a i ≠ 0 → i.val ≤ l.val)
    (hb : R+A+h ≤ H) (hv : v*d ≤ X+H) :
    (numerator a v t l).natAbs ≤ 2^(2*H) := by
  have hs := sum_bound (w:=fun i => (2:ℚ)^v*W i.val - T*r^i.val) ha hd
    (fun i => hw _ (by omega))
  have hh : (∑ i, (a i:ℚ)*W i.val) = 0 := by exact_mod_cast he
  simp only [mul_sub,mul_left_comm (a _ : ℚ) ((2:ℚ)^v),
    mul_left_comm (a _ : ℚ) T,sum_sub_distrib,← mul_sum,hh,mul_zero,zero_sub,abs_neg] at hs
  have hsize : |(numerator a v t l:ℚ)| ≤ 2^(2*H) := by
    apply le_of_mul_le_mul_left _ (show (0:ℚ)<2^X by positivity)
    calc
      _ ≤ |T| * |(numerator a v t l:ℚ)| := mul_le_mul_of_nonneg_right ht (abs_nonneg _)
      _ = 2^(v*l.val)*|T*∑ i, (a i:ℚ)*r^i.val| := by
        rw [represent hr hl,abs_mul,abs_of_pos (by positivity : 0<(2:ℚ)^(v*l.val)),
          mul_left_comm,abs_mul T]
      _ ≤ 2^(v*l.val)*2^(R+A+h) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ _ := by
        rw [← pow_add,← pow_add]
        have := Nat.mul_le_mul_left v (show l.val ≤ d by omega)
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [← Int.cast_abs,← Int.natCast_natAbs] at hsize
  exact_mod_cast hsize

/-- A grid with at most h bits of error per sample is impossible
once the precision dominates (d+1)(h+log₂(d+1)+8) times the
two-logarithm factor. The index d is fixed by the two size inequalities. -/
theorem no_grid (hr : r = (3:ℚ)^t/2^v) (hr₀ : 1 ≤ r) (hr₁ : r ≤ 3)
    (ht : 2^X ≤ |T|) (ht' : |T| ≤ 2^(X+h))
    (hw : ∀ i ≤ 2*d, |(2:ℚ)^v*W i - T*r^i| ≤ 2^h)
    (hd : d+1 ≤ 2^R) (hb : (d+1)*(h+R+8) ≤ H)
    (hx : h < X) (hlo : v*d ≤ X+H) (hhi : X+H < v*(d+1))
    (hk : t*d ≤ (2*H)*2^L)
    (hv : 10^12*(2*H)*(L+1)^2 ≤ v) : False := by
  let A := (h+R+5)*d+1
  have hA : R+A+h+2*d+1 ≤ H := by unfold A; nlinarith only [hb,Nat.zero_le d]
  obtain ⟨a,⟨i,hi⟩,ha,he⟩ := relation hr hr₀ hr₁ ht' hw hd
    (show A = _ from rfl) (by omega)
  let S := univ.filter (fun i => a i ≠ 0)
  obtain ⟨l,hl,hmax⟩ := exists_max_image S Fin.val ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hal := (mem_filter.mp hl).2
  have hl' (j) (hj : a j ≠ 0) : j.val ≤ l.val :=
    hmax j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  have hpos : 0 < l.val := by
    by_contra! hn
    rw [sum_eq_single l] at he
    · have hz := (mul_eq_zero.mp he).resolve_left hal
      have hs := hw l.val (by omega)
      rw [hz,Int.cast_zero,mul_zero,zero_sub,abs_neg,show l.val = 0 by omega,
        pow_zero,mul_one] at hs
      exact (pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2) hx).not_ge (ht.trans hs)
    · intro j _ hj
      by_cases hz : a j = 0
      · rw [hz,zero_mul]
      have := hl' j hz
      exact (hj (Fin.ext (by omega))).elim
    · simp
  have hn := numerator_size hr ht hw hd ha he hl' (show R+A+h ≤ H by omega) hlo
  have hH : 0 < 2*H := by omega
  have hv' : 2*H < v := by
    have h := Nat.le_mul_of_pos_right (10^12*(2*H)) (by positivity : 0<(L+1)^2)
    omega
  have hsmall := (ha l).trans (Nat.pow_le_pow_right (by decide) (show A ≤ 2*H by omega))
  have heq := Padic.bound hsmall hn hH
    ((Nat.mul_le_mul_left t (show l.val ≤ d by omega)).trans hk) hv (congruent hl')
  rw [← heq,Int.natAbs_mul,Int.natAbs_pow] at hn
  have hp : 2^v ≤ 3^t := by
    rw [hr,le_div_iff₀ (by positivity),one_mul] at hr₀
    exact_mod_cast hr₀
  have hp' : 2^v ≤ (a l).natAbs * 3^(t*l.val) :=
    (hp.trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right t hpos))).trans (Nat.le_mul_of_pos_left _
        (Int.natAbs_pos.mpr hal))
  exact (Nat.pow_lt_pow_right (by decide) hv').not_ge (hp'.trans hn)

end Bounds.Entropy.Grid
