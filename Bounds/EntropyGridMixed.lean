import Bounds.EntropyGrid

/-! Arbitrary separated column positions and monotone row cutoffs.
The exponents of 3 are rounded separately at each row and column,
so both ratios stay between 1 and 3 throughout the array. -/

namespace Bounds.Entropy.Grid
open Finset

def lift (n : ℕ) := Nat.clog 3 (2^n)
def scale (n : ℕ) : ℚ := 3^lift n / 2^n
def width (b : ℕ → ℕ) (j : ℕ) := b (j+1)-b j

lemma lift_mono : Monotone lift := fun _ _ h =>
  Nat.clog_mono_right _ (Nat.pow_le_pow_right (by decide) h)

lemma lift_le (n : ℕ) : lift n ≤ n :=
  Nat.clog_le_of_le_pow (Nat.pow_le_pow_left (by decide) _)

lemma lift_hi (n : ℕ) : 2^n ≤ 3^lift n := Nat.le_pow_clog (by decide) _

lemma scale_lo (n : ℕ) : 1 ≤ scale n := by
  rw [scale,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast lift_hi n

lemma scale_hi (n : ℕ) : scale n ≤ 3 := by
  rw [scale,div_le_iff₀ (by positivity)]
  suffices 3^lift n ≤ 3*2^n by exact_mod_cast this
  rcases eq_or_ne n 0 with rfl|hn
  · have : lift 0 = 0 := Nat.eq_zero_of_le_zero (lift_le _)
    simp [this]
  have hp : 1 < 2^n := Nat.one_lt_pow hn (by decide)
  have hq : 0 < lift n := Nat.clog_pos (by decide) hp
  have hu : (3:ℕ)^(lift n).pred < 2^n := Nat.pow_pred_clog_lt_self (by decide) hp
  rw [← Nat.succ_pred_eq_of_pos hq,pow_succ']
  exact Nat.mul_le_mul_left _ hu.le

lemma scale_zero : scale 0 = 1 := by
  have : lift 0 = 0 := Nat.eq_zero_of_le_zero (lift_le _)
  simp [scale,this]

variable {d R h H X v L : ℕ} {T : ℚ} {α : Fin (d+1) → ℕ}
    {b : ℕ → ℕ} {Y : Fin (d+1) → ℕ → ℤ}

private lemma transition (hb : Monotone b) (j : ℕ) :
    ((3:ℚ)^width (lift ∘ b) j / 2^width b j) * scale (b j) = scale (b (j+1)) := by
  rw [scale,scale,div_mul_div_comm,← pow_add,← pow_add,width,width]
  simp only [Function.comp_apply]
  rw [Nat.sub_add_cancel (lift_mono (hb (Nat.le_succ _))),Nat.sub_add_cancel (hb (Nat.le_succ _))]

private lemma jump_size (hb : Monotone b)
    (hw : ∀ i, ∀ j ≤ d, |(2:ℚ)^width b j * Y i j -
      T*scale (α i)*scale (b j)| ≤ 2^h)
    (i : Fin (d+1)) (j : Fin d) :
    ((2:ℤ)^width b (j.val+1)*Y i (j.val+1) -
      3^width (lift ∘ b) j.val * Y i j.val).natAbs ≤ 2^(h+2) := by
  let r := (3:ℚ)^width (lift ∘ b) j.val / 2^width b j.val
  let e (u : ℕ) := (2:ℚ)^width b u * Y i u - T*scale (α i)*scale (b u)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 3 :=
    (le_mul_of_one_le_right hr.le (scale_lo (b j.val))).trans
      ((transition hb j.val).le.trans (scale_hi _))
  have he : (2:ℚ)^width b (j.val+1)*Y i (j.val+1) -
      3^width (lift ∘ b) j.val * Y i j.val = e (j.val+1)-r*e j.val := by
    have hp : r*2^width b j.val = 3^width (lift ∘ b) j.val :=
      div_mul_cancel₀ _ (by positivity)
    have ht : r*scale (b j.val) = scale (b (j.val+1)) := transition hb _
    unfold e
    rw [← hp,← ht]
    ring
  have he' : |e (j.val+1)-r*e j.val| ≤ 2^(h+2) := by
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_pos hr]
    refine (add_le_add (hw i _ j.isLt) (mul_le_mul hr' (hw i _ j.isLt.le)
      (abs_nonneg _) (by norm_num))).trans ?_
    rw [pow_add]
    linarith
  rw [← he] at he'
  have hz : |(2:ℤ)^width b (j.val+1)*Y i (j.val+1) -
      3^width (lift ∘ b) j.val * Y i j.val| ≤ 2^(h+2) := by exact_mod_cast he'
  rw [← Int.natCast_natAbs] at hz
  exact_mod_cast hz

/-- The columns need not be equally spaced, and the rows need not
come from the same set as the columns. -/
theorem no_array
    (ht : 2^X ≤ |T|) (ht' : |T| ≤ 2^(X+h))
    (hw : ∀ i, ∀ j ≤ d, |(2:ℚ)^width b j * Y i j -
      T*scale (α i)*scale (b j)| ≤ 2^h)
    (hα : ∀ i j, i < j → α i+v ≤ α j)
    (hu : ∀ i, α i ≤ X+H)
    (hb : Monotone b) (hb₀ : b 0 = 0) (hb' : X+H < b (d+1))
    (hd : d+1 ≤ 2^R) (hsize : (d+1)*(h+R+5) ≤ H)
    (hx : h < X) (hk : X ≤ H*2^L)
    (hv : 10^12*(2*H)*(L+1)^2 ≤ v) : False := by
  let V (i) := (2:ℚ)^width b 0 * Y i 0
  have he₀ (i) : |V i - T*scale (α i)| ≤ 2^h := by
    simpa only [V,hb₀,scale_zero,mul_one] using hw i 0 (Nat.zero_le _)
  have hY (i) : |V i| ≤ 2^(X+h+2) := by
    have hz := abs_add_le (V i - T*scale (α i)) (T*scale (α i))
    rw [sub_add_cancel,abs_mul T,abs_of_nonneg (zero_le_one.trans (scale_lo _))] at hz
    refine (hz.trans (add_le_add (he₀ i)
      (mul_le_mul ht' (scale_hi _) (zero_le_one.trans (scale_lo _)) (by positivity)))).trans ?_
    have hh : (2:ℚ)^h ≤ 2^(X+h) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add _ _ 2]
    linarith
  let A := (h+R+5)*d+1
  have hA : R+A+h+2 ≤ H := by unfold A; nlinarith only [hsize]
  have hrow : width b 0 + ∑ j ∈ range d, width b (j+1) = b (d+1) := by
    have he : (∑ j ∈ range d, width b (j+1)) = b (d+1)-b 1 :=
      sum_range_tsub (f:=fun j => b (j+1)) (fun _ _ h => hb (Nat.add_le_add_right h _)) d
    rw [he,width,hb₀,Nat.sub_zero,Nat.add_sub_of_le (hb (by omega : 0+1 ≤ d+1))]
  obtain ⟨a,ha',ha,he⟩ := mixed_relation hY (jump_size hb hw) hd (show A = _ from rfl)
    (by rw [hrow]; omega)
  have he' : (∑ i, (a i:ℚ)*V i) = 0 := by
    have hh : (∑ i, (a i:ℚ)*Y i 0) = 0 := by exact_mod_cast he
    simp only [V,mul_left_comm (a _ : ℚ) ((2:ℚ)^width b 0),← mul_sum,hh,mul_zero]
  apply no_relation (β:=lift ∘ α) ht he₀ hd ha ha' he' hα hu (fun i => lift_hi _)
    _ (by omega) hx (by omega) hv
  intro i
  refine (lift_le _).trans ((hu i).trans ?_)
  have hu' : H ≤ H*2^L := Nat.le_mul_of_pos_right _ (by positivity)
  rw [mul_assoc]
  omega

end Bounds.Entropy.Grid
