import Bounds.LadderWeights
import Mathlib.Tactic.FieldSimp

/-!
# Tilted binomial moments

Consider the values T r^u for a rational r slightly above 1.
Vanishing initial moments give a small initial segment of the
tilted moments. The sign bound controls later ones by a sliding
window of previous moments. Neither estimate uses asymptotics.
-/

namespace Bounds.Ladder
open Finset

/-- The binomial transform at the geometric sample positions. -/
def tilted (s : Finset ℕ) (p : ℕ → ℚ) (T r : ℚ) (j : ℕ) : ℚ :=
  moment s (fun u => p u * (T * r^u)) j

private theorem binom_sum (r : ℚ) {v n : ℕ} (h : v < n) :
    (∑ i ∈ range n, (r-1)^i * v.choose i) = r^v := by
  calc
    _ = ∑ i ∈ range (v+1), (r-1)^i * v.choose i := by
      refine (sum_subset (range_mono h) ?_).symm
      intro i _ hi
      have : v < i := by simp at hi; omega
      simp [Nat.choose_eq_zero_of_lt this]
    _ = _ := by simpa using (add_pow (r-1) 1 v).symm

private theorem binom_shift {u j n : ℕ} {r : ℚ}
    (hr : 1 < r) (hu : u < n) (hj : j < n) :
    (∑ i ∈ range n, (u.choose i:ℚ) * (r-1)^i * i.choose j) =
      ((r-1)/r)^j * r^u * u.choose j := by
  have h1 : (∑ i ∈ range j, (u.choose i:ℚ) * (r-1)^i * i.choose j) = 0 :=
    sum_eq_zero (fun i hi => by simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)])
  rw [show n = j + (n-j) by omega, sum_range_add, h1, zero_add]
  calc
    _ = ((u.choose j:ℚ) * (r-1)^j) *
        ∑ i ∈ range (n-j), (r-1)^i * (u-j).choose i := by
      rw [mul_sum]
      refine sum_congr rfl (fun i _ => ?_)
      have hc : (u.choose (j+i):ℚ) * (j+i).choose j =
          (u.choose j:ℚ) * (u-j).choose i := by
        have := Nat.choose_mul (n:=u) (Nat.le_add_right j i)
        rw [Nat.add_sub_cancel_left] at this
        exact_mod_cast this
      rw [pow_add, mul_right_comm, hc]
      ring
    _ = _ := by
      rw [binom_sum r (by omega)]
      by_cases hj' : j ≤ u
      · have hr0 : r ≠ 0 := by linarith
        rw [div_pow,show r^u = r^j*r^(u-j) by rw [← pow_add,Nat.add_sub_of_le hj']]
        field_simp
      · simp [Nat.choose_eq_zero_of_lt (by omega : u < j)]

private def shiftedTilt (s : Finset ℕ) (p : ℕ → ℚ) (T r : ℚ) (i : ℕ) :=
  T * moment s p i * (r-1)^i

private theorem tilt_shift {s : Finset ℕ} {n j : ℕ} {r : ℚ}
    (hs : s ⊆ range n) (hr : 1 < r) (hj : j < n)
    (p : ℕ → ℚ) (T : ℚ) :
    moment (range n) (shiftedTilt s p T r) j =
      ((r-1)/r)^j * tilted s p T r j := by
  unfold shiftedTilt tilted moment
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun u hu => ?_)
  calc
    _ = T * p u * ∑ i ∈ range n, (u.choose i:ℚ) * (r-1)^i * i.choose j := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [binom_shift hr (mem_range.mp (hs hu)) hj]; ring

/-- If r - 1 lies strictly above 2^(-h-1) and r ≤ 2, this lower
bound holds also after division by r. -/
theorem gamma_lower {r : ℚ} {h : ℕ} (hr : 1 < r)
    (hl : 1 ≤ 2^(h+1) * (r-1)) (hu : r ≤ 2) :
    1 ≤ 2^(h+2) * ((r-1)/r) := by
  rw [← mul_div_assoc, le_div_iff₀ (by linarith), pow_succ]
  linarith

private theorem invert_scale {g x E : ℚ} {h e k : ℕ}
    (hg : 0 < g) (hl : 1 ≤ 2^h * g) (hk : k ≤ e)
    (hb : g^k * |x| ≤ E) :
    |x| ≤ 2^(h*e) * E := by
  have he : 0 ≤ E := le_trans (by positivity) hb
  calc
    _ ≤ (2^h * g)^k * |x| :=
      le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hl)
    _ = 2^(h*k) * (g^k * |x|) := by rw [mul_pow,pow_mul,mul_assoc]
    _ ≤ _ := by
      gcongr
      norm_num

/-- The amplification between moments is exponential only in n
and in h times the window width e + 1, not in h*n. -/
theorem tilt_next {s : Finset ℕ} {p : ℕ → ℚ} {n m e k h : ℕ} {T r E : ℚ}
    (hs : s ⊆ range n) (he : s.card ≤ m+e)
    (hm : ∀ j, j < m → moment s p j = 0)
    (hT : 0 ≤ T) (hr : 1 < r) (hl : 1 ≤ 2^h * ((r-1)/r))
    (hk : e < k) (hkn : k < n)
    (hprev : ∀ j, j < k → |tilted s p T r j| ≤ E) :
    |tilted s p T r k| ≤ 2^(h*(e+1)+7*n) * E := by
  let g := (r-1)/r
  have hr' : 0 < r := by linarith
  have hg : 0 < g := div_pos (by linarith) hr'
  have hg' : g ≤ 1 := (div_le_iff₀ hr').mpr (by linarith)
  obtain ⟨S,hS,hc,hW⟩ := moment_cuts hs he hm
  have hw : ∀ i ∈ range n, 0 ≤ shiftedTilt s p T r i * weight S i := by
    intro i hi
    unfold shiftedTilt
    rw [show T * moment s p i * (r-1)^i * weight S i =
        T * (moment s p i * weight S i) * (r-1)^i by ring]
    exact mul_nonneg (mul_nonneg hT (hW i hi)) (pow_nonneg (by linarith) _)
  let j := k-(e+1)
  have hj : j+(e+1)=k := by unfold j; omega
  have hwin : ∀ u, j ≤ u → u < k →
      |moment (range n) (shiftedTilt s p T r) u| ≤ g^j * E := by
    intro u hu hu'
    rw [tilt_shift hs hr (hu'.trans hkn),abs_mul,abs_of_pos (pow_pos hg _)]
    exact mul_le_mul (pow_le_pow_of_le_one hg.le hg' hu) (hprev u hu')
      (abs_nonneg _) (by positivity)
  have hb := slide hS hw (by omega : j + S.card < k) hkn hwin
  rw [tilt_shift hs hr hkn,abs_mul,abs_of_pos (pow_pos hg _)] at hb
  rw [pow_add,mul_assoc]
  apply invert_scale hg hl (le_refl (e+1))
  apply le_of_mul_le_mul_left _ (pow_pos hg j)
  rw [← mul_assoc, ← pow_add,hj, mul_left_comm (g^j) (2^(7*n))]
  exact hb

theorem exp_mul {x y : ℚ} {a b : ℕ}
    (hx : |x| ≤ 2^a) (hy : |y| ≤ 2^b) :
    |x*y| ≤ 2^(a+b) := by
  rw [abs_mul,pow_add]
  exact mul_le_mul hx hy (abs_nonneg _) (by positivity)

theorem exp_sum {ι : Type} {f : ι → ℚ} {s : Finset ι} {n p : ℕ}
    (hs : s.card ≤ 2^n) (hf : ∀ i ∈ s, |f i| ≤ 2^p) :
    |∑ i ∈ s, f i| ≤ 2^(n+p) := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hf).trans
  rw [sum_const, nsmul_eq_mul, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

theorem card_bound {s : Finset ℕ} {n : ℕ} (hs : s ⊆ range n) : s.card ≤ 2^n := by
  exact (card_le_card hs).trans (by rw [card_range]; exact n.lt_two_pow_self.le)

theorem choose_bound {i n : ℕ} (hi : i ∈ range n) (j : ℕ) :
    |(i.choose j:ℚ)| ≤ 2^n := by
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast (Nat.choose_le_two_pow i j).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (mem_range.mp hi).le)

/-- The initial Taylor bound. The leading m zero moments give a
uniformly small bound at the first e + 1 tilted moments. -/
theorem tilt_initial {s : Finset ℕ} {p : ℕ → ℚ} {n m e k h h' A P : ℕ} {T r : ℚ}
    (hs : s ⊆ range n) (hm : ∀ j, j < m → moment s p j = 0)
    (hp : ∀ u ∈ s, |p u| ≤ 2^P) (hT : |T| ≤ 2^A)
    (hr : 1 < r) (hr' : 2^h * (r-1) ≤ 1) (hl : 1 ≤ 2^h' * ((r-1)/r))
    (hk : k ≤ e) (hkn : k < n)
    (hgap : h'*e + A + P + 4*n ≤ h*m) :
    |tilted s p T r k| ≤ 1 := by
  have ga : 0 < (r-1)/r := by exact div_pos (by linarith) (by linarith)
  have hlm : ∀ j, |moment s p j| ≤ 2^(n+(P+n)) := by
    exact fun j => exp_sum (card_bound hs)
      (fun i hi => exp_mul (hp i hi) (choose_bound (hs hi) j))
  have hu : r-1 ≤ 1 := by
    calc
      _ ≤ 2^h * (r-1) := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
      _ ≤ _ := hr'
  have hsmall {i : ℕ} (hi : m ≤ i) : |(2:ℚ)^(h*m) * (r-1)^i| ≤ 2^0 := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)),pow_zero]
    calc
      _ ≤ (2:ℚ)^(h*m) * (r-1)^m := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by linarith) hu hi) (by positivity)
      _ = (2^h * (r-1))^m := by rw [pow_mul, mul_pow]
      _ ≤ 1 := pow_le_one₀ (mul_nonneg (by positivity) (by linarith)) hr'
  have hsm : |(2:ℚ)^(h*m) * moment (range n) (shiftedTilt s p T r) k|
      ≤ 2^(n+(A+(n+(P+n))+0+n)) := by
    unfold moment
    rw [mul_sum]
    apply exp_sum (card_bound (Subset.refl _))
    intro i hi
    by_cases hmi : i < m
    · simp only [shiftedTilt, hm i hmi, mul_zero,zero_mul,abs_zero]
      positivity
    unfold shiftedTilt
    rw [show (2:ℚ)^(h*m) * (T * moment s p i * (r-1)^i * i.choose k) =
      T * moment s p i * ((2:ℚ)^(h*m) * (r-1)^i) * i.choose k by ring]
    exact exp_mul (exp_mul (exp_mul hT (hlm i)) (hsmall (by omega))) (choose_bound hi k)
  rw [tilt_shift hs hr hkn, abs_mul, abs_mul, abs_of_pos (pow_pos ga _),
      abs_of_pos (show 0 < (2:ℚ)^(h*m) by positivity)] at hsm
  rw [mul_left_comm] at hsm
  have hsmall' := invert_scale (x:=(2:ℚ)^(h*m) * tilted s p T r k) ga hl hk
    (by rw [abs_mul, abs_of_pos (show 0 < (2:ℚ)^(h*m) by positivity)]; exact hsm :
      _ ≤ (2:ℚ)^(n+(A+(n+(P+n))+0+n)))
  rw [abs_mul, abs_of_pos (show 0 < (2:ℚ)^(h*m) by positivity), ← pow_add] at hsmall'
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℚ)^(h*m) by positivity)
  rw [mul_one]
  exact hsmall'.trans (pow_le_pow_right₀ (by norm_num) (by omega))

end Bounds.Ladder
