import Bounds.LadderCross

/-!
# Use a short window around the first nonzero moment

After scaling by its natural size, the binomial transform has a
nonzero integer entry at the first nonzero index. Later entries have
a geometrically decaying bound. A short interval therefore suffices
to recover the leading entry from a window of small measurements.
-/

namespace Bounds.Ladder
open Finset

def localRow (m : ℕ) (r : ℚ) (A : ℕ → ℚ) (i : ℕ) := A i * (r-1)^(i-m)

private theorem local_tilt {U : Finset ℕ} {n j m : ℕ} {T r : ℚ} {p : ℕ → ℚ}
    (hU : U ⊆ range n) (hr : 1 < r) (hj : j < n)
    (hm : ∀ i < m, moment U p i = 0) :
    tilted U p T r j =
      level m T r j * moment (range n) (localRow m r (moment U p)) j := by
  have hrp : 0 < r := by linarith
  have hg : 0 < (r-1)/r := div_pos (sub_pos.mpr hr) hrp
  apply mul_left_cancel₀ (pow_ne_zero j hg.ne')
  rw [← tilt_shift hU hr hj, level, ← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero j hg.ne')]
  rw [moment,moment,mul_sum]
  refine sum_congr rfl (fun i hi => ?_)
  by_cases h : i < m
  · simp only [shiftedTilt,localRow,hm i h,mul_zero,zero_mul]
  · simp only [shiftedTilt,localRow]
    rw [show (r-1)^i = (r-1)^m*(r-1)^(i-m) by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
    ring

private theorem local_size {n m : ℕ} {A : ℕ → ℚ} {r : ℚ}
    (hr : 1 < r) (hu : r ≤ 2)
    (hA : ∀ i, |A i| ≤ 2^(10*n)) (j : ℕ) :
    |moment (range n) (localRow m r A) j| ≤ 2^(12*n) := by
  have hh : ∀ i : ℕ, |(r-1)^i| ≤ 2^0 := by
    intro i
    rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hr.le) _),pow_zero]
    exact pow_le_one₀ (by linarith) (by linarith)
  rw [show 12*n=n+((10*n+0)+n) by omega]
  exact exp_sum (card_bound (Subset.refl _)) (fun i hi =>
    exp_mul (exp_mul (hA i) (hh (i-m))) (choose_bound hi j))

private def trunc (f : ℕ → ℚ) (b i : ℕ) : ℚ := if i < b then f i else 0

private theorem local_tail {n m h e : ℕ} {A : ℕ → ℚ} {r : ℚ}
    (hr : 1 < r) (hu : r ≤ 2) (hr' : 2^h*(r-1) ≤ 1)
    (hA : ∀ i, |A i| ≤ 2^(10*n)) (j : ℕ) :
    2^(h*e) * |moment (range n) (localRow m r A) j -
      moment (range n) (trunc (localRow m r A) (m+e)) j| ≤ 2^(12*n) := by
  rw [show 12*n=n+((10*n+0)+n) by omega]
  rw [← abs_of_pos (show (0:ℚ) < 2^(h*e) by positivity), ← abs_mul,
    moment, moment, ← sum_sub_distrib,mul_sum]
  apply exp_sum (card_bound (Subset.refl _))
  intro i hi
  by_cases ht : i < m+e
  · simp only [trunc,if_pos ht,sub_self,mul_zero,abs_zero]
    positivity
  have hp := sub_nonneg.mpr hr.le
  have hpow : |(2:ℚ)^(h*e)*(r-1)^(i-m)| ≤ 2^0 := by
    rw [abs_of_nonneg (by positivity),pow_zero]
    calc
      _ ≤ (2:ℚ)^(h*e)*(r-1)^e :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp (by linarith) (by omega))
          (by positivity)
      _ ≤ 1 := by rw [pow_mul, ← mul_pow]; exact pow_le_one₀ (by positivity) hr'
  rw [trunc,if_neg ht,zero_mul,sub_zero]
  unfold localRow
  rw [← mul_assoc,mul_left_comm ((2:ℚ)^(h*e))]
  exact exp_mul (exp_mul (hA i) hpow) (choose_bound hi j)

private theorem scaled {a b c : ℕ} {x y : ℚ}
    (h : a+b ≤ c) (hy : 2^c ≤ y) (hx : y*|x| ≤ 2^a) : |x| ≤ 1/2^b := by
  have h' : (2:ℚ)^a * 2^b * |x| ≤ 2^a := by
    rw [← pow_add]
    exact (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num) h).trans hy)
      (abs_nonneg _)).trans hx
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < 2^a by positivity)
  rw [mul_one,mul_comm |x|, ← mul_assoc]
  exact h'

private theorem local_small {n m R j : ℕ} {A : ℕ → ℚ} {r T : ℚ}
    (hr : 1 < r) (hu : r ≤ 2)
    (hA : ∀ i, |A i| ≤ 2^(10*n))
    (hR : 0 < R) (hn : n ≤ 64*R)
    (hw : 2^(1600*R) < level m T r j ∧ level m T r j ≤ 2^(4600*R))
    (hg : Near (10000*R) (8*n + 100*R + 2*n)
      (level m T r j * moment (range n) (localRow m r A) j)) :
    |moment (range n) (localRow m r A) j| ≤ 1/2^(800*R+1) := by
  have hp : 0 < level m T r j := lt_trans (by positivity) hw.1
  have hs : |level m T r j * moment (range n) (localRow m r A) j|
      ≤ 2^(4600*R+12*n) :=
    exp_mul ((abs_of_pos hp).trans_le hw.2) (local_size hr hu hA j)
  have hb := round_small hg (by omega) (by omega) hs
  rw [abs_mul,abs_of_pos hp] at hb
  exact scaled (by omega) hw.1.le hb

private theorem truncated_window {n m h e R j : ℕ} {A : ℕ → ℚ} {r T : ℚ}
    (hr : 1 < r) (hu : r ≤ 2) (hr' : 2^h*(r-1) ≤ 1)
    (hA : ∀ i, |A i| ≤ 2^(10*n))
    (hR : 0 < R) (hn : n ≤ 64*R) (he : 2800*R ≤ h*e)
    (hw : 2^(1600*R) < level m T r j ∧ level m T r j ≤ 2^(4600*R))
    (hg : Near (10000*R) (8*n + 100*R + 2*n)
      (level m T r j * moment (range n) (localRow m r A) j)) :
    |moment (range n) (trunc (localRow m r A) (m+e)) j| ≤ 1/2^(800*R) := by
  have h₁ := local_small hr hu hA hR hn hw hg
  have ht := local_tail (m:=m) (e:=e) hr hu hr' hA j
  have h₂ := scaled (c:=h*e) (b:=800*R+1) (by omega) le_rfl ht
  have hs : (1:ℚ)/2^(800*R+1) + 1/2^(800*R+1) = 1/2^(800*R) := by
    rw [pow_succ]
    ring
  refine le_trans ?_ ((add_le_add h₁ h₂).trans hs.le)
  simpa only [sub_sub_cancel] using abs_sub
    (moment (range n) (localRow m r A) j)
    (moment (range n) (localRow m r A) j -
      moment (range n) (trunc (localRow m r A) (m+e)) j)

theorem no_local_window {U : Finset ℕ} {n m h L R : ℕ} {T r : ℚ} {p : ℕ → ℤ}
    (hU : U ⊆ range n) (hn : n ≤ 64*R)
    (hh : 1000000 ≤ h) (hh' : h ≤ R) (hm : 2*L ≤ h*m) (hm' : m < n)
    (hL : 1000000*R ≤ L)
    (hr : 1 < r) (hu : r ≤ 2) (hr' : 2^h*(r-1) ≤ 1) (hl : 1 ≤ 2^(h+2)*((r-1)/r))
    (hT : |T| ≤ 2^(2*L)) (hT' : 2^(L/2) ≤ T)
    (hp : ∀ i ∈ U, |(p i:ℚ)| ≤ 2^(8*n))
    (hp₀ : ∀ i < m, moment U (fun u => (p u:ℚ)) i = 0)
    (hp₁ : 1 ≤ |moment U (fun u => (p u:ℚ)) m|)
    (hg : ∀ i ∈ U, Near (10000*R) (100*R) (T * r^i)) : False := by
  obtain ⟨k,e,hk,he,hw⟩ := level_window hh hh' hm hL hr hr' hl hT hT'
  let A := moment U (fun u => (p u:ℚ))
  let x := trunc (localRow m r A) (m+e)
  have hA (i : ℕ) : |A i| ≤ 2^(10*n) := by
    rw [show 10*n=n+(8*n+n) by omega]
    exact exp_sum (card_bound hU) (fun u hu => exp_mul (hp u hu) (choose_bound (hU hu) i))
  have hw' (j : ℕ) (hj : k ≤ j) (hj' : j ≤ k+e) :
      |moment (range n) x j| ≤ 1/2^(800*R) := by
    have hg' := near_tilt hU hp hg j
    rw [local_tilt hU hr (by omega : j < n) hp₀] at hg'
    exact truncated_window hr hu hr' hA (by omega) hn he (hw j hj hj') hg'
  have hx₁ (i : ℕ) (hi : i < m) : x i = 0 := by
    simp [x,trunc,localRow,A,hp₀ i hi]
  have hx₂ (i : ℕ) (hi : m+e ≤ i) : x i = 0 := by
    simp [x,trunc,not_lt.mpr hi]
  have hx := bound_entry hx₁ hx₂ (by omega : k ≤ m) (by omega) hm' hw'
  have hep : e ≠ 0 := by rintro rfl; rw [mul_zero] at he; omega
  have hx₀ : 1 ≤ |x m| := by
    simpa [x,trunc,localRow,A,show m < m+e by omega] using hp₁
  have hlt : (2:ℚ)^(7*n) * (1/2^(800*R)) < 1 := by
    rw [mul_one_div,div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  exact hlt.not_ge (hx₀.trans hx)

end Bounds.Ladder
