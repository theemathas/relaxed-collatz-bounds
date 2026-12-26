import Bounds.LadderVariableUpper

/-! Simultaneous estimate for every real cap in a growing interval. -/

noncomputable section
namespace Bounds.Variable
open Density Real Finset
open scoped Classical

variable {N x k : ℕ} {c E L F : ℝ}

private theorem root_bound (hL : 0 ≤ L) (h : E ≤ 2*(k:ℝ)) :
    √(E*L) ≤ 2*√((k:ℝ)*L) := by
  calc
    _ ≤ √(4*(k*L)) := Real.sqrt_le_sqrt (by
      linarith only [mul_le_mul_of_nonneg_right h hL,mul_nonneg (Nat.cast_nonneg k) hL])
    _ = _ := by
      rw [sqrt_mul (by norm_num),show √(4:ℝ) = 2 by
        rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]

private theorem room (hL : 1 ≤ L) (h : 2*(1+log L) ≤ c*√E) :
    ((⌊L⌋₊+1:ℕ):ℝ) ≤ exp (25*c*√E) := by
  have hP := zero_lt_one.trans_le hL
  have h₁ : ((⌊L⌋₊+1:ℕ):ℝ) ≤ 2*L := by
    rw [Nat.cast_succ]
    linarith only [hL,Nat.floor_le hP.le]
  apply h₁.trans
  rw [←log_le_iff_le_exp (by positivity),log_mul (by norm_num) hP.ne']
  linarith only [h,log_nonneg hL,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem upper :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (E : ℝ), 2 ≤ E → E ≤ log N →
      2*(1+log (log N)) ≤ c*√E →
      mass N (fun x => ∃ F : ℝ, E ≤ F ∧ F ≤ log N ∧
        ¬ ∃ a b e, Trace x a b 1 e ∧ (e:ℝ) ≤ F ∧
          (a:ℝ)+b+√(F*log x)/200000000 ≤ 3/log (4/3)*log x) ≤
        8*N*exp (-(100*c)*√E) := by
  obtain ⟨c,hc,h⟩ := mass_upper
  refine ⟨c,hc,?_⟩
  intro N E hE hL hm
  let Q (k x : ℕ) := (E ≤ 2*(k:ℝ) ∧ (k:ℝ) ≤ log N) ∧
    ¬ Success k (√(k*log N)/100000000) x
  apply le_trans (mass_bind (H:=⌊log (N:ℝ)⌋₊+1) Q ?_
    (r:=8*N*exp (-(125*c)*√E)) ?_)
  · apply (mul_le_mul_of_nonneg_right
      (room (by linarith only [hE,hL] : 1 ≤ log N) hm) (by positivity)).trans
    rw [mul_left_comm,←exp_add]
    exact le_of_eq (by ring_nf)
  · intro x hx hbad
    obtain ⟨F,hf,hg,hh⟩ := hbad
    have hl : log x ≤ log N := by
      by_cases hp : 0 < x
      · exact log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hx.le)
      rw [Nat.eq_zero_of_le_zero (not_lt.mp hp),Nat.cast_zero,log_zero]
      exact log_nat_nonneg _
    have h₁ : F ≤ 2*(⌊F⌋₊:ℝ) := by linarith only [hf,hE,Nat.lt_floor_add_one F]
    refine ⟨⌊F⌋₊,Nat.lt_succ_of_le (Nat.floor_mono hg),⟨hf.trans h₁,
      (Nat.floor_le (by linarith only [hf,hE])).trans hg⟩,fun hs => hh ?_⟩
    apply hs.weaken (Nat.floor_le (by linarith only [hf,hE]))
    have h₂ := sqrt_le_sqrt (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) ⌊F⌋₊))
    linarith only [root_bound (log_nat_nonneg x) h₁,h₂]
  intro k _
  by_cases hk : E ≤ 2*(k:ℝ) ∧ (k:ℝ) ≤ log N
  · have h₁ : √E ≤ 2*√(k:ℝ) := by
      simpa using root_bound (L:=1) zero_le_one hk.1
    have h₂ := mul_le_mul_of_nonneg_left h₁ hc.le
    apply le_trans (mass_mono le_rfl (Q:=fun x => ¬ Success k
      (√(k*log N)/100000000) x) (fun _ _ hp => hp.2))
    apply le_trans (h N k (by linarith only [hE,hk.1]) hk.2 (by linarith only [h₂,hm]))
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [h₂])) (by positivity)
  rw [mass_zero (fun _ _ hq => hk hq.1)]
  positivity

#print axioms upper
end Bounds.Variable
