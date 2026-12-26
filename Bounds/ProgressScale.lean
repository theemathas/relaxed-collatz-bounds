import Bounds.PowerCut

/-! Substitute logarithmic scale bounds for the integer constraints
in the progression estimate. -/
noncomputable section
namespace Bounds.Progress
open Resample Real Filter

theorem floor_budget (M B : ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ N e : ℕ, L*(e+1:ℝ) ≤ log N →
      M ≤ N ∧ B*e ≤ scale N ∧ 0 < log N ∧ 1 ≤ scale N ∧
        log N ≤ 2004*(scale N:ℝ) := by
  let L := 2004*((M:ℝ)+B+2)
  have hl : 1 ≤ L := by unfold L; linarith [Nat.cast_nonneg (α:=ℝ) M,Nat.cast_nonneg (α:=ℝ) B]
  refine ⟨L,hl,fun N e h => ?_⟩
  have hp : 0 < L := zero_lt_one.trans_le hl
  have hh := (le_mul_of_one_le_right hp.le
    (by simp : (1:ℝ) ≤ (e:ℝ)+1)).trans h
  have hh' : 0 < log N := hp.trans_le hh
  have hn : 0 < N := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at hh'
  have hM : M ≤ N := by
    have he := log_le_sub_one_of_pos (show 0 < (N:ℝ) by positivity)
    unfold L at hh
    exact_mod_cast (show (M:ℝ) ≤ N by linarith [Nat.cast_nonneg (α:=ℝ) B])
  have he := (log_le_log (by positivity : 0 < (N:ℝ))
    (by exact_mod_cast (show N ≤ 2*N by omega) : (N:ℝ) ≤ ↑(2*N:ℕ))).trans (log_small hn)
  have ht : 1 ≤ scale N := by
    unfold L at hh
    exact_mod_cast (show (1:ℝ) ≤ scale N by
      linarith [Nat.cast_nonneg (α:=ℝ) M,Nat.cast_nonneg (α:=ℝ) B])
  have hu : log N ≤ 2004*(scale N:ℝ) := by
    linarith only [he,show (1:ℝ) ≤ scale N by exact_mod_cast ht]
  refine ⟨hM,?_,hh',ht,hu⟩
  have hb : 2004*(B:ℝ) ≤ L := by unfold L; linarith [Nat.cast_nonneg (α:=ℝ) M]
  exact_mod_cast (show (B:ℝ)*e ≤ scale N by
    linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) e),h,hu,hl])

theorem merge_loss {A K u v l h s : ℝ} (ha : 0 < A) (hk : 0<K) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hl : 0 < l) (hh : l ≤ h) (hs : 0 < s) (he : l ≤ 2004*s) :
    A*u+4*v+A/h+K/s ≤ (A+4+2004*K)*(u+v+1/l) := by
  have h₁ := div_le_div_of_nonneg_left ha.le hl hh
  have h₂ : K/s ≤ 2004*K/l := (div_le_div_iff₀ hs hl).mpr (by
    linarith only [mul_le_mul_of_nonneg_left he hk.le])
  simp only [div_eq_mul_inv,one_mul] at h₁ h₂ ⊢
  nlinarith only [h₁,h₂,mul_nonneg ha.le hv, mul_nonneg hk.le hu,mul_nonneg hk.le hv,
    inv_pos.mpr hl,hu]

end Bounds.Progress
