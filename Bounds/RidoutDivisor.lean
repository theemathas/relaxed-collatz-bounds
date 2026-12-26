import Bounds.RidoutBoxBasic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The integer numerator after clearing the denominators of
an Euler moment has two large explicit factors. No coprimality
of the bases is required. -/

noncomputable section
namespace Bounds.Ridout
open Finset Real
open scoped Classical

variable {n : ℕ} {d : Fin n → ℕ} {r s : ℕ}
variable {X Y a b : Fin n → ℕ} {c : Box d → ℤ} {j : Fin n → ℕ}

def valAt (c : Box d → ℤ) (j : Fin n → ℕ) (x : Fin n → ℚ) :=
  ∑ v, (c v:ℚ) * ∏ i, (((v i).val:ℚ)^j i * x i^(v i).val)

def num (c : Box d → ℤ) (j X Y : Fin n → ℕ) :=
  ∑ v, c v * ∏ i, (((v i).val:ℤ)^j i * ((X i:ℤ)^(d i-(v i).val) * (Y i:ℤ)^(v i).val))

theorem clear (hX : ∀ i, 0 < X i) :
    (num c j X Y:ℚ) =
      (∏ i, (X i:ℚ)^d i) * valAt c j (fun i => (Y i:ℚ) / X i) := by
  unfold num valAt
  push_cast
  rw [Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_left_comm,← prod_mul_distrib]
  apply congrArg ((c v:ℚ) * ·)
  refine prod_congr rfl fun i _ => ?_
  have hx : (X i:ℚ) ≠ 0 := by exact_mod_cast (hX i).ne'
  have hd : (v i).val ≤ d i := Nat.le_of_lt_succ (v i).isLt
  rw [div_pow,show (X i:ℚ)^d i = (X i:ℚ)^(d i-(v i).val) * X i^(v i).val by
    rw [← pow_add,Nat.sub_add_cancel hd]]
  field_simp

def leftWeight (a : Fin n → ℕ) (v : Box d) := ∑ i, a i*(d i-(v i).val)
def rightWeight (b : Fin n → ℕ) (v : Box d) := ∑ i, b i*(v i).val

theorem powers {u w : ℕ}
    (ha : ∀ i, r^a i ∣ X i) (hb : ∀ i, s^b i ∣ Y i)
    (hu : ∀ v, c v ≠ 0 → u ≤ leftWeight a v)
    (hw : ∀ v, c v ≠ 0 → w ≤ rightWeight b v) :
    (r:ℤ)^u*s^w ∣ num c j X Y := by
  unfold num
  apply dvd_sum
  intro v _
  by_cases hv : c v = 0
  · simp [hv]
  apply dvd_mul_of_dvd_right
  rw [prod_mul_distrib,prod_mul_distrib]
  apply dvd_mul_of_dvd_right
  apply mul_dvd_mul
  · apply dvd_trans (pow_dvd_pow _ (hu v hv))
    rw [leftWeight,← prod_pow_eq_pow_sum]
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (by exact_mod_cast ha i) _
  · apply dvd_trans (pow_dvd_pow _ (hw v hv))
    rw [rightWeight,← prod_pow_eq_pow_sum]
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (by exact_mod_cast hb i) _

theorem lower_log {A B : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hX : ∀ i, 0 < X i)
    (ha : ∀ i, r^a i ∣ X i) (hb : ∀ i, s^b i ∣ Y i)
    (hA : ∀ v, c v ≠ 0 → A ≤ leftWeight a v * log r)
    (hB : ∀ v, c v ≠ 0 → B ≤ rightWeight b v * log s)
    (hc : c ≠ 0)
    (hn : valAt c j (fun i => (Y i:ℚ) / X i) ≠ 0) :
    A+B ≤ (∑ i, (d i:ℝ)*log (X i)) +
      log |(valAt c j (fun i => (Y i:ℚ) / X i):ℝ)| := by
  let T := univ.filter (fun v => c v ≠ 0)
  have ht : T.Nonempty := by
    by_contra! h
    apply hc
    ext u
    by_contra hu
    exact notMem_empty u (h ▸ (show u ∈ T from mem_filter.mpr ⟨mem_univ _,hu⟩))
  obtain ⟨v,hv,hv'⟩ := exists_min_image T (leftWeight a) ht
  obtain ⟨w,hw,hw'⟩ := exists_min_image T (rightWeight b) ht
  have hp := powers (j:=j) (c:=c) ha hb
    (fun u h => hv' u (mem_filter.mpr ⟨mem_univ _,h⟩))
    (fun u h => hw' u (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hx (i) : 0 < (X i:ℚ) := Nat.cast_pos.mpr (hX i)
  have hxp : 0 < ∏ i, (X i:ℚ)^d i := prod_pos fun i _ => by have := hx i; positivity
  have hq := clear (c:=c) (Y:=Y) (j:=j) hX
  have nz : (num c j X Y:ℚ) ≠ 0 := hq ▸ mul_ne_zero hxp.ne' hn
  have hin : num c j X Y ≠ 0 := by exact_mod_cast nz
  have hb' : (r:ℤ)^(leftWeight a v)*s^(rightWeight b w) ≤ |num c j X Y| :=
    Int.le_of_dvd (abs_pos.mpr hin) (by
      rcases abs_choice (num c j X Y) with h|h <;> rw [h]
      · exact hp
      · exact dvd_neg.mpr hp)
  have hl : (r:ℝ)^(leftWeight a v)*s^(rightWeight b w) ≤ |((num c j X Y:ℚ):ℝ)| :=
    by exact_mod_cast hb'
  have hlog := log_le_log (by positivity) hl
  rw [hq,Rat.cast_mul,abs_mul,abs_of_pos (by exact_mod_cast hxp :
      0 < ((∏ i, (X i:ℚ)^d i : ℚ):ℝ)),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_mul (by exact_mod_cast hxp.ne')
        (abs_ne_zero.mpr (by exact_mod_cast hn))] at hlog
  rw [Rat.cast_prod, log_prod (by intro i _; have := hx i; positivity)] at hlog
  simp only [Rat.cast_pow,Rat.cast_natCast,log_pow] at hlog
  exact (add_le_add (hA _ (mem_filter.mp hv).2) (hB _ (mem_filter.mp hw).2)).trans hlog

end Bounds.Ridout
