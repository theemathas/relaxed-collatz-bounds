import Bounds.Tensor
import Bounds.Block

/-! The tensor test on cuts of the sparse affine expansion. Each cut
uses all terms strictly below its binary exponent. The parity check
allows ties, zero coefficients and signed coefficients. -/

namespace Bounds.Tensor
open Finset RelaxedCollatz

variable {J D x y a B q b : ℕ} {c : Fin J → ℤ} {i j : Fin J → ℕ}

def cut (c : Fin J → ℤ) (i j : Fin J → ℕ) (b : ℕ) : ℚ :=
  ∑ t ∈ univ.filter (fun t => j t < b), (c t:ℚ) * ratio (i t) (j t)

/-- The coefficient at the threshold survives after reduction modulo
two. Products and inverses of powers of three are immaterial. -/
def Marked (c : Fin J → ℤ) (j : Fin J → ℕ) (b : ℕ) : Prop :=
  ¬ (2:ℤ) ∣ ∑ t ∈ univ.filter (fun t => j t = b), c t

private lemma clear_one {u v r s : ℕ} (hu : u ≤ r) (hs : s ≤ v) (z : ℤ) :
    (3:ℚ)^r * (z * ratio u v) = 2^s * (↑(z * 3^(r-u) * 2^(v-s)):ℚ) := by
  unfold ratio
  push_cast
  rw [show (3:ℚ)^r = 3^(r-u) * 3^u by rw [←pow_add,Nat.sub_add_cancel hu],
      show (2:ℚ)^v = 2^(v-s) * 2^s by rw [←pow_add,Nat.sub_add_cancel hs]]
  field_simp

private lemma clear_below (h : ∀ t, j t < b → i t ≤ q) (D x : ℕ) :
    ∃ z : ℤ, (3:ℚ)^q * (D*x+cut c i j b) = z := by
  refine ⟨(3:ℤ)^q*(D*x)+∑ t ∈ univ.filter (fun t => j t < b),
    c t * 3^(q-i t) * 2^(j t - 0),?_⟩
  unfold cut
  rw [mul_add,mul_sum,Int.cast_add,Int.cast_sum]
  refine congrArg₂ (·+·) (by push_cast; ring) (sum_congr rfl ?_)
  intro t ht
  simpa using clear_one (h t (mem_filter.mp ht).2) (Nat.zero_le (j t)) (c t)

private lemma odd_three (k : ℕ) : (2:ℤ) ∣ 3^k - 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

private lemma clear_above {r : ℕ}
    (he : (D:ℚ)*x + ∑ t, (c t:ℚ)*ratio (i t) (j t) = D * ratio a B * y)
    (ha : a ≤ r) (hi : ∀ t, i t ≤ r) (hB : b < B) :
    ∃ z : ℤ, (3:ℚ)^r * (D*x + cut c i j b) = 2^b*z ∧
      (Marked c j b → ¬ (2:ℤ) ∣ z) := by
  let f (t : Fin J) := c t * 3^(r-i t) * 2^(j t-b)
  let g := (D*y:ℤ) * 3^(r-a) * 2^(B-b)
  let S := univ.filter (fun t => ¬ j t < b)
  refine ⟨g - ∑ t ∈ S, f t, ?_,?_⟩
  · have h : (D:ℚ)*x+cut c i j b =
        ((D*y:ℤ):ℚ) * ratio a B - ∑ t ∈ S, (c t:ℚ) * ratio (i t) (j t) := by
      rw [eq_sub_iff_add_eq]
      unfold S cut
      rw [add_assoc,sum_filter_add_sum_filter_not,he]
      push_cast
      ring
    rw [h,mul_sub,Int.cast_sub,Int.cast_sum,mul_sub,mul_sum,mul_sum,
      clear_one ha hB.le]
    refine congrArg₂ (·-·) rfl (sum_congr rfl ?_)
    exact fun t ht => clear_one (hi t) (not_lt.mp (mem_filter.mp ht).2) (c t)
  intro hm hz
  have hg : (2:ℤ) ∣ g := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have hv : (2:ℤ) ∣ ∑ t ∈ S, f t := by
    simpa using dvd_sub hg hz
  have h : (2:ℤ) ∣ (∑ t ∈ S, f t) - ∑ t ∈ univ.filter (fun t => j t = b), c t := by
    unfold S
    rw [sum_filter,sum_filter,←sum_sub_distrib]
    apply dvd_sum
    intro t _
    rcases lt_trichotomy (j t) b with ht|ht|ht
    · simp [ht,ht.ne]
    · simp only [ht,lt_self_iff_false,not_false_eq_true,ite_true]
      unfold f
      rw [ht,Nat.sub_self,pow_zero,mul_one]
      simpa [mul_sub] using dvd_mul_of_dvd_right (odd_three (r-i t)) (c t)
    · rw [if_pos (not_lt.mpr ht.le),if_neg ht.ne',sub_zero]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  exact hm (by simpa using dvd_sub hv h)

theorem integral_cut
    (he : (D:ℚ)*x + ∑ t, (c t:ℚ)*ratio (i t) (j t) = D * ratio a B * y)
    (h : ∀ t, j t < b → i t ≤ q) (hB : b < B) :
    ∃ z : ℤ, (3:ℚ)^q * (D*x + cut c i j b) = 2^b*z ∧
      (Marked c j b → IsCoprime (2:ℤ) z) := by
  let r := q + a + ∑ t, i t
  have hr : q ≤ r := by unfold r; omega
  have hi (t) : i t ≤ r := le_trans
    (single_le_sum (f:=i) (fun _ _ => Nat.zero_le _) (mem_univ t)) (by unfold r; omega)
  obtain ⟨u,hu⟩ := clear_below (c:=c) h D x
  obtain ⟨v,hv,hm⟩ := clear_above (r:=r) he (by unfold r; omega) hi hB
  rw [show (3:ℚ)^r = 3^(r-q)*3^q by rw [←pow_add,Nat.sub_add_cancel hr],
      mul_assoc,hu] at hv
  have he' : (3:ℤ)^(r-q)*u = 2^b*v := by exact_mod_cast hv
  have hp : IsCoprime (2:ℤ) 3 := ⟨-1,1,by decide⟩
  have hd : (2:ℤ)^b ∣ u := hp.pow.dvd_of_dvd_mul_left (he'.symm ▸ dvd_mul_right _ _)
  obtain ⟨z,hz⟩ := hd
  refine ⟨z,hu.trans (by exact_mod_cast hz),?_⟩
  intro hmark
  rw [hz,mul_left_comm] at he'
  have hez := mul_left_cancel₀ (by positivity : (2:ℤ)^b ≠ 0) he'
  have hn : ¬ (2:ℤ) ∣ z := by
    intro h'
    exact hm hmark (hez ▸ dvd_mul_of_dvd_right h' _)
  exact ⟨-(z/2),1,by omega⟩

private lemma size_cut {R : ℕ} (hJ : J ≤ 2^R)
    (h : ∀ t, (c t).natAbs ≤ 2^R ∧ ratio (i t) (j t) ≤ 2^R) (b : ℕ) :
    |cut c i j b| ≤ 2^(3*R) := by
  let S := univ.filter (fun t => j t < b)
  apply (abs_sum_le_sum_abs _ _).trans
  have hs : S.card ≤ 2^R := (card_filter_le _ _).trans (by simpa using hJ)
  calc
    _ ≤ ∑ _ ∈ S, (2:ℚ)^R * 2^R := by
      apply sum_le_sum
      intro t _
      rw [abs_mul,abs_of_pos (ratio_pos _ _),←Int.cast_abs,←Nat.cast_natAbs]
      exact mul_le_mul (by exact_mod_cast (h t).1) (h t).2 (ratio_pos _ _).le (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,show 3*R = R+(R+R) by omega,pow_add,pow_add]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {w : κ → ℤ} {p : κ → ι → ℕ} {t : κ} {u v E A d k R X : ℕ}

/-- A cut can be placed anywhere before the final binary exponent.
At coordinates used by the distinguished monomial, place it at a
jump with odd total coefficient. Only earlier ternary exponents
contribute to the denominator at that cut. -/
theorem sparse_obstruction
    (he : (D:ℚ)*x + ∑ t, (c t:ℚ)*ratio (i t) (j t) = D * ratio a B * y)
    (hJ : J ≤ 2^R) (hX : D*x ≤ 2^X)
    (hh : ∀ t, (c t).natAbs ≤ 2^R ∧ ratio (i t) (j t) ≤ 2^R)
    (q b : ι → ℕ) (hb : ∀ i, b i < B)
    (hq : ∀ l r, j r < b l → i r ≤ q l)
    (hm : ∀ l, p t l ≠ 0 → Marked c j (b l))
    (hd : ∀ j, (∑ l, p j l) = d) (hc : Cancel w p d k)
    (ha : (∑ t, (w t).natAbs) ≤ 2^A)
    (hw : ∀ t, w t ≠ 0 → weight q (p t) ≤ u)
    (ht : weight b (p t) = v)
    (hs : ∀ j, j ≠ t → w j ≠ 0 → v+E ≤ weight b (p j))
    (hct : ¬ (2:ℤ)^E ∣ w t)
    (hgap : 3^u * 2^(A+d+X*(k-1)+3*R*d) < 2^v) : False := by
  choose z hz hy using fun l => integral_cut he (hq l) (hb l)
  have hx : |(D:ℚ)*x| ≤ 2^X := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hX
  exact obstruction hd hc hx (fun l => size_cut hJ hh (b l)) ha hz hw ht hs hct
    (fun l hl => hy l (hm l hl)) hgap

#print axioms sparse_obstruction

end Bounds.Tensor
