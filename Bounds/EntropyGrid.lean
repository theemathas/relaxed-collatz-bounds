import Bounds.EntropyGridRelation
import Bounds.EntropyPadic

/-! Forbid near-integer geometric strings when the denominator is a
power of 2, the numerator a comparable power of 3, and the errors
are small enough to admit a short elimination. -/

namespace Bounds.Entropy.Grid
open Finset

variable {R A X h v t d L H : ℕ} {W : ℕ → ℤ} {r T : ℚ}
  {a : Fin (d+1) → ℤ} {l : Fin (d+1)}

variable {α β : Fin (d+1) → ℕ} {V : Fin (d+1) → ℚ}

private def numerator (a : Fin (d+1) → ℤ) (α β : Fin (d+1) → ℕ) (l : Fin (d+1)) : ℤ :=
  ∑ i, a i * 3^β i * 2^(α l-α i)

private lemma congruent (hl : ∀ i, a i ≠ 0 → i.val ≤ l.val)
    (hα : ∀ i j, i < j → α i+v ≤ α j) :
    (2:ℤ)^v ∣ a l * 3^β l - numerator a α β l := by
  rw [numerator,← sum_erase_add _ _ (mem_univ l),Nat.sub_self,
    pow_zero,mul_one,sub_add_cancel_right]
  apply dvd_neg.mpr
  apply dvd_sum
  intro i hi
  by_cases h : a i = 0
  · simp [h]
  have hne := (mem_erase.mp hi).1
  have hlt := lt_of_le_of_ne (hl i h) (fun he => hne (Fin.ext he))
  have := hα i l hlt
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

private lemma represent (hl : ∀ i, a i ≠ 0 → i.val ≤ l.val)
    (hα : ∀ i j, i < j → α i+v ≤ α j) :
    (numerator a α β l:ℚ) = 2^α l*∑ i, (a i:ℚ)*(3^β i/2^α i) := by
  rw [numerator,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : a i = 0
  · simp [hi]
  have hle : α i ≤ α l := by
    rcases lt_or_eq_of_le (hl i hi) with h|h
    · exact (Nat.le_add_right _ _).trans (hα i l h)
    · rw [Fin.ext h]
  push_cast
  have h : (2:ℚ)^α l = 2^α i*2^(α l-α i) := by
    rw [← pow_add,Nat.add_sub_of_le hle]
  rw [h]
  field_simp

private lemma numerator_size
    (ht : 2^X ≤ |T|)
    (hw : ∀ i, |V i - T*(3^β i/2^α i)| ≤ 2^h)
    (hd : d+1 ≤ 2^R) (ha : ∀ i, (a i).natAbs ≤ 2^A)
    (he : (∑ i, (a i:ℚ) * V i) = 0)
    (hl : ∀ i, a i ≠ 0 → i.val ≤ l.val)
    (hα : ∀ i j, i < j → α i+v ≤ α j)
    (hb : R+A+h ≤ H) (hv : α l ≤ X+H) :
    (numerator a α β l).natAbs ≤ 2^(2*H) := by
  have hs := sum_bound ha hd hw
  simp only [mul_sub,mul_left_comm (a _ : ℚ) T,sum_sub_distrib,
    ← mul_sum,he,zero_sub,abs_neg] at hs
  have hsize : |(numerator a α β l:ℚ)| ≤ 2^(2*H) := by
    apply le_of_mul_le_mul_left _ (show (0:ℚ)<2^X by positivity)
    calc
      _ ≤ |T| * |(numerator a α β l:ℚ)| := mul_le_mul_of_nonneg_right ht (abs_nonneg _)
      _ = 2^α l*|T*∑ i, (a i:ℚ)*(3^β i/2^α i)| := by
        rw [represent hl hα,abs_mul,abs_of_pos (by positivity : 0<(2:ℚ)^α l),
          mul_left_comm,abs_mul T]
      _ ≤ 2^α l*2^(R+A+h) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ _ := by
        rw [← pow_add,← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [← Int.cast_abs,← Int.natCast_natAbs] at hsize
  exact_mod_cast hsize

/-- The sampled ratios admit no short relation, even after perturbing
their scaled values by up to 2^h. The binary exponents only need to
be separated and lie below the height cutoff. -/
theorem no_relation
    (ht : 2^X ≤ |T|)
    (hw : ∀ i, |V i - T*(3^β i/2^α i)| ≤ 2^h)
    (hd : d+1 ≤ 2^R) (ha : ∀ i, (a i).natAbs ≤ 2^A)
    (ha' : ∃ i, a i ≠ 0) (he : (∑ i, (a i:ℚ)*V i) = 0)
    (hα : ∀ i j, i < j → α i+v ≤ α j)
    (hu : ∀ i, α i ≤ X+H)
    (hβ : ∀ i, 2^α i ≤ 3^β i) (hk : ∀ i, β i ≤ (2*H)*2^L)
    (hb : R+A+h ≤ H) (hx : h < X) (hH : 0 < H)
    (hv : 10^12*(2*H)*(L+1)^2 ≤ v) : False := by
  obtain ⟨i,hi⟩ := ha'
  let S := univ.filter (fun i => a i ≠ 0)
  obtain ⟨l,hl,hmax⟩ := exists_max_image S Fin.val ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hal := (mem_filter.mp hl).2
  have hl' (j) (hj : a j ≠ 0) : j.val ≤ l.val :=
    hmax j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  have hpos : 0 < l.val := by
    by_contra! hn
    rw [sum_eq_single l] at he
    · have hz := (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hal)
      have hs := hw l
      rw [hz,zero_sub,abs_neg,abs_mul,abs_of_pos (by positivity :
        (0:ℚ) < 3^β l/2^α l)] at hs
      have hr : (1:ℚ) ≤ 3^β l/2^α l := by
        rw [le_div_iff₀ (by positivity),one_mul]
        exact_mod_cast hβ l
      exact (pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2) hx).not_ge
        (ht.trans ((le_mul_of_one_le_right (abs_nonneg _) hr).trans hs))
    · intro j _ hj
      by_cases hz : a j = 0
      · simp [hz]
      have := hl' j hz
      exact (hj (Fin.ext (by omega))).elim
    · simp
  have hn := numerator_size ht hw hd ha he hl' hα hb (hu l)
  have hv' : 2*H < v := by
    have h := Nat.le_mul_of_pos_right (10^12*(2*H)) (by positivity : 0<(L+1)^2)
    omega
  have hsmall := (ha l).trans (Nat.pow_le_pow_right (by decide) (show A ≤ 2*H by omega))
  have heq := Padic.bound hsmall hn (by omega) (hk l) hv (congruent hl' hα)
  rw [← heq,Int.natAbs_mul,Int.natAbs_pow] at hn
  have hu₀ : v ≤ α l := (Nat.le_add_left _ _).trans (hα 0 l hpos)
  have hp : 2^v ≤ (a l).natAbs * 3^β l :=
    ((Nat.pow_le_pow_right (by decide) hu₀).trans (hβ l)).trans
      (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hal))
  exact (Nat.pow_lt_pow_right (by decide) hv').not_ge (hp.trans hn)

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

  let V (i : Fin (d+1)) := (2:ℚ)^v * W i.val
  let α (i : Fin (d+1)) := v*i.val
  let β (i : Fin (d+1)) := t*i.val
  have hw' (i : Fin (d+1)) : |V i - T*(3^β i/2^α i)| ≤ 2^h := by
    unfold V β α
    rw [pow_mul,pow_mul,← div_pow,← hr]
    exact hw _ (by omega)
  have he' : (∑ i, (a i:ℚ)*V i) = 0 := by
    have hh : (∑ i, (a i:ℚ)*W i.val) = 0 := by exact_mod_cast he
    simp only [V,mul_left_comm (a _ : ℚ) ((2:ℚ)^v),← mul_sum,hh,mul_zero]
  apply no_relation ht hw' hd ha ⟨i,hi⟩ he' _ _ _ _ (show R+A+h ≤ H by omega)
    hx (by omega) hv
  · intro i j hij
    unfold α
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left v hij
  · intro i
    exact (Nat.mul_le_mul_left v (show i.val ≤ d by omega)).trans hlo
  · intro i
    unfold α β
    rw [pow_mul,pow_mul]
    rw [hr,le_div_iff₀ (by positivity),one_mul] at hr₀
    exact Nat.pow_le_pow_left (by exact_mod_cast hr₀) _
  · intro i
    exact (Nat.mul_le_mul_left t (show i.val ≤ d by omega)).trans hk

end Bounds.Entropy.Grid
