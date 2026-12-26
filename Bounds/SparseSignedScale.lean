import Bounds.SparseReverseIterate
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Uniform displacement bounds and the quantitative effect of translating
an ordinary contraction to a signed one. All thresholds are independent
of the inputs for each fixed c.
-/

namespace Bounds.Sparse
open RelaxedCollatz

variable {J H n : ℕ} {d : ℚ}

theorem Expansion.abs_le (p : Expansion J H n d) : |d| ≤ ((J*H*H:ℕ):ℚ) := by
  obtain ⟨c,i,j,h,rfl⟩ := p
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin J, (H:ℚ)*H := by
      refine Finset.sum_le_sum ?_
      intro t _
      obtain ⟨hc,_,_,hu⟩ := h t
      rw [abs_mul,abs_of_pos (ratio_pos _ _)]
      have hc' : |(c t:ℚ)| ≤ H := by
        rw [← Int.cast_abs,← Nat.cast_natAbs]
        exact_mod_cast hc
      exact mul_le_mul hc' hu (ratio_pos _ _).le (by positivity)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      ring

theorem Expansion.zscale (p : Expansion J H n d) (c : ℤ) :
    Expansion J ((c.natAbs+2)*H) n (c*d) := by
  obtain ⟨f,i,j,h,he⟩ := p
  refine ⟨fun t => c*f t,i,j,?_,?_⟩
  · intro t
    obtain ⟨hc,hn,hl,hu⟩ := h t
    have hk : (H:ℚ) ≤ (((c.natAbs+2)*H:ℕ):ℚ) :=
      by exact_mod_cast Nat.le_mul_of_pos_left H (by omega : 0 < c.natAbs+2)
    refine ⟨?_,hn,hl.trans (mul_le_mul_of_nonneg_right hk (ratio_pos ..).le),hu.trans hk⟩
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (by omega) hc
  · rw [← he,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro t _
    rw [Int.cast_mul,mul_assoc]

end Bounds.Sparse

namespace Bounds.Signed
open RelaxedCollatz
open Bounds.Sparse (cap cap_pos cap_ge_q Expansion)
open Bounds.Sparse.Reverse (size cap_size)

def spread (c : ℤ) := (c.natAbs+2)*size
def error (c : ℤ) := (c.natAbs+1)*(51000000*size*size+1)
def threshold (c : ℤ) := 10000*cap*error c

variable {c : ℤ} {x X n : ℕ} {d : ℚ}

theorem spread_le (c : ℤ) : 2*cap ≤ spread c :=
  Nat.mul_le_mul (by omega) cap_size

theorem threshold_lower (c : ℤ) : 10000*cap*(c.natAbs+1) ≤ threshold c :=
  Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))

theorem ten (h : threshold c ≤ x) : 10*c.natAbs ≤ x := by
  have hl := (threshold_lower c).trans h
  rw [Nat.mul_assoc] at hl
  have hp := Nat.le_mul_of_pos_left (c.natAbs+1) cap_pos
  omega

theorem small (p : Expansion 51000000 size n d) (hx : threshold c ≤ x) :
    10000*cap*|d| ≤ (x:ℚ) ∧ 10000*cap*|(c:ℚ)*d| ≤ (x:ℚ) := by
  have hb : |d| ≤ ((51000000*size*size+1:ℕ):ℚ) :=
    p.abs_le.trans (by exact_mod_cast Nat.le_succ _)
  have he : (10000:ℚ)*cap*error c ≤ x := by exact_mod_cast hx
  have hc : (1:ℚ) ≤ ((c.natAbs+1:ℕ):ℚ) := by exact_mod_cast (by omega : 1 ≤ c.natAbs+1)
  have h₁ : |d| ≤ error c := by
    unfold error
    rw [Nat.cast_mul]
    exact hb.trans (le_mul_of_one_le_left (by positivity) hc)
  have h₂ : |(c:ℚ)*d| ≤ error c := by
    unfold error
    rw [Nat.cast_mul,abs_mul,← Int.cast_abs,← Nat.cast_natAbs]
    exact mul_le_mul (by exact_mod_cast Nat.le_succ c.natAbs) hb (abs_nonneg _) (by positivity)
  have hp : (0:ℚ) ≤ 10000*cap :=
    mul_nonneg (by norm_num) (Nat.cast_nonneg (α:=ℚ) cap)
  exact ⟨(mul_le_mul_of_nonneg_left h₁ hp).trans he,
    (mul_le_mul_of_nonneg_left h₂ hp).trans he⟩

private theorem relax {u : ℚ} (hu : 10000*cap*|u| ≤ (x:ℚ)) :
    10000*|u| ≤ (x:ℚ) := by
  have h : (1:ℚ) ≤ cap := by linarith [cap_ge_q]
  linarith [mul_le_mul_of_nonneg_right h (abs_nonneg u)]

theorem upper_forward {R : ℚ} {z : ℤ} (hx : 0 < x)
    (hl : 2001/2000 ≤ R) (hu : R ≤ cap)
    (hb : 10000*cap*|R*z-x| ≤ (x:ℚ)) :
    0 < z ∧ 4001*z ≤ 4000*(x:ℤ) ∧ (x:ℤ) ≤ 2*cap*z := by
  have hpos : (0:ℚ) < x := by exact_mod_cast hx
  have bad := relax hb
  have h₁ := le_abs_self (R*z-x)
  have h₂ := neg_le_abs (R*z-x)
  have hz : (0:ℚ) < z := pos_of_mul_pos_right (by linarith : 0 < R*z) (by linarith)
  have high : (4001:ℚ)*z ≤ 4000*x := by
    linarith [mul_le_mul_of_nonneg_right hl hz.le]
  have low : (x:ℚ) ≤ 2*cap*z := by
    linarith [mul_le_mul_of_nonneg_right hu hz.le]
  exact ⟨by exact_mod_cast hz,by exact_mod_cast high,by exact_mod_cast low⟩

theorem above_cut {z : ℕ} (hx : threshold c ≤ x) (hz : x ≤ 2*cap*z) :
    0 < 2*(z:ℤ)+c := by
  have h := (threshold_lower c).trans (hx.trans hz)
  rw [Nat.mul_comm 10000,Nat.mul_assoc,Nat.mul_comm 2,Nat.mul_assoc] at h
  have hh := Nat.le_of_mul_le_mul_left h cap_pos
  omega

theorem reverse_ratio {R : ℚ} {Y : ℕ} (hy : 0 < Y)
    (hs : 2001*X ≤ 2000*Y) (hb : 10000*cap*|R*Y-X| ≤ (Y:ℚ)) :
    R ≤ 2000/2001 + 1/10000 := by
  have hs' : (2001:ℚ)*X ≤ 2000*Y := by exact_mod_cast hs
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < Y)
  linarith [relax hb,le_abs_self (R*Y-X)]

theorem upper_reverse {R : ℚ} {z : ℤ} (hx : 0 < x)
    (hl : 1 ≤ cap*R) (hu : R ≤ 2000/2001 + 1/10000)
    (hb : 10000*cap*|R*x-z| ≤ (x:ℚ)) :
    0 < z ∧ 4001*z ≤ 4000*(x:ℤ) ∧ (x:ℤ) ≤ 2*cap*z := by
  have hpos : (0:ℚ) < x := by exact_mod_cast hx
  have low : (x:ℚ) ≤ 2*cap*z := by
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (R*x-z)) (Nat.cast_nonneg (α:=ℚ) cap),
      mul_le_mul_of_nonneg_right hl hpos.le]
  have high : (4001:ℚ)*z ≤ 4000*x := by
    linarith [relax hb,neg_le_abs (R*x-z),mul_le_mul_of_nonneg_right hu hpos.le]
  have hz : (0:ℚ) < z := pos_of_mul_pos_right (hpos.trans_le low) (by positivity)
  exact ⟨by exact_mod_cast hz,by exact_mod_cast high,by exact_mod_cast low⟩

end Bounds.Signed
