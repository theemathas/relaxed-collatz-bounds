import Bounds.RidoutPoint
import Bounds.RidoutDivisor
import Bounds.RidoutBox

/-! Comparing the central support of the numerator to the Taylor index.
All three sets of weights may depend on the tuple of points. -/
noncomputable section
namespace Bounds.Ridout
open Finset Real
open scoped Classical

variable {n r s C : ℕ} {d a b M : Fin n → ℕ} {A B g : Fin n → ℝ}
variable {L ε : ℝ} {v : Box d}

theorem left_mass (hd : ∀ i, 0 < d i) (hl : 0 < L)
    (hw : ∀ i, L*A i = d i * ((a i:ℝ)*log r))
    (h : |∑ i, (((v i).val:ℝ)/d i - 1/2)*A i| ≤ ε*n) :
    L*((∑ i, A i)/2 - ε*n) ≤ leftWeight a v * log r := by
  have he : L * ((∑ i, A i)/2 - ∑ i, (((v i).val:ℝ)/d i - 1/2)*A i) =
      leftWeight a v * log r := by
    rw [leftWeight,Nat.cast_sum,Finset.sum_mul,div_eq_mul_inv,Finset.sum_mul,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hv : (v i).val ≤ d i := Nat.le_of_lt_succ (v i).isLt
    have hh : (0:ℝ) < d i := Nat.cast_pos.mpr (hd i)
    rw [← div_eq_mul_inv, Nat.cast_mul,Nat.cast_sub hv,mul_sub,mul_div_assoc',mul_left_comm L _ (A i),hw i]
    field_simp
    ring
  exact (mul_le_mul_of_nonneg_left
    (sub_le_sub_left ((le_abs_self _).trans h) _) hl.le).trans_eq he

theorem right_mass (hd : ∀ i, 0 < d i) (hl : 0 < L)
    (hw : ∀ i, L*B i = d i * ((b i:ℝ)*log s))
    (h : |∑ i, (((v i).val:ℝ)/d i - 1/2)*B i| ≤ ε*n) :
    L*((∑ i, B i)/2 - ε*n) ≤ rightWeight b v * log s := by
  have he : L * ((∑ i, B i)/2 + ∑ i, (((v i).val:ℝ)/d i - 1/2)*B i) =
      rightWeight b v * log s := by
    rw [rightWeight,Nat.cast_sum,Finset.sum_mul,div_eq_mul_inv,Finset.sum_mul,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hh : (0:ℝ) < d i := Nat.cast_pos.mpr (hd i)
    rw [← div_eq_mul_inv, Nat.cast_mul,mul_add,mul_div_assoc',mul_left_comm L _ (B i),hw i]
    field_simp
    ring
  rw [← he]
  apply mul_le_mul_of_nonneg_left _ hl.le
  linarith only [(neg_le_abs _).trans h]

theorem balance (p : ∀ i, Point r s C (M i))
    (ha : ∀ i, L*A i = d i * (p i).A)
    (hb : ∀ i, L*B i = d i * (p i).B)
    (hg : ∀ i, L*g i = d i * (p i).loss) :
    L * ((∑ i, A i) + (∑ i, B i) + (∑ i, g i)) =
      2 * (∑ i, (d i:ℝ)*log (p i).X) + ∑ i, (d i:ℝ)*M i := by
  simp only [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_add,mul_add,ha,hb,hg,Point.loss]
  ring

theorem tie (hd : ∀ i, 0 < d i) (hl : 0 < L)
    (hr : 0 < r) (hs : 0 < s) (p : ∀ i, Point r s C (M i))
    (ha : ∀ i, L*A i = d i * (p i).A)
    (hb : ∀ i, L*B i = d i * (p i).B)
    (hg : ∀ i, L*g i = d i * (p i).loss)
    {c : Box d → ℤ} {j : Fin n → ℕ} {K : ℝ} (hk : 0 < K)
    (hc : c ≠ 0)
    (hw : ∀ v, c v ≠ 0 →
      |∑ i, (((v i).val:ℝ)/d i - 1/2)*A i| ≤ ε*n ∧
      |∑ i, (((v i).val:ℝ)/d i - 1/2)*B i| ≤ ε*n)
    (hn : valAt c j (fun i => (p i).x) ≠ 0)
    (hU : |(valAt c j (fun i => (p i).x):ℝ)| ≤
      K * exp (L*(2*ε*n - (∑ i, g i)/2))) :
    (∑ i, (d i:ℝ)*M i) ≤ 2*log K + 8*L*ε*n := by
  have hlo := lower_log hr hs (fun i => (p i).hx)
    (fun i => (p i).ha) (fun i => (p i).hb)
    (fun v hv => left_mass hd hl ha (hw v hv).1)
    (fun v hv => right_mass hd hl hb (hw v hv).2) hc hn
  have hlog := log_le_log (abs_pos.mpr (by exact_mod_cast hn)) hU
  rw [log_mul hk.ne' (exp_pos _).ne',log_exp] at hlog
  unfold Point.x at hlog
  linarith only [balance p ha hb hg,hlo,hlog]

end Bounds.Ridout
