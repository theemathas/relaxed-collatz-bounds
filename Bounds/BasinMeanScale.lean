import Bounds.BasinMeanContract
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Selecting a scale for each horizon

A controlled block is chosen at most the fourth root of the
horizon. This leaves room for concentration by a further repetition.
-/
noncomputable section
namespace Bounds.BasinMean
open Real Density
open scoped Classical

variable {C ε r : ℝ} {L m n : ℕ}

theorem score_abs (n x : ℕ) : |score n x| ≤ n := by
  unfold score
  rw [abs_le]
  have h := mul_le_mul_of_nonneg_right μ_half (Nat.cast_nonneg (α:=ℝ) n)
  have h' : (best n x:ℝ) ≤ n := by exact_mod_cast best_bound n x
  constructor <;> linarith only [h,h',Nat.cast_nonneg (α:=ℝ) (best n x),
    mul_nonneg μ_nonneg (Nat.cast_nonneg (α:=ℝ) n),Nat.cast_nonneg (α:=ℝ) n]

theorem gap_le (n : ℕ) : gap n ≤ n := by
  rw [←avg_gap n]
  exact (avg_mono n (fun x => (le_abs_self _).trans (score_abs n x))).trans_eq (avg_const ..)

theorem initial (hc : 1 ≤ C) : Control C 1 1 := by
  refine ⟨by norm_num,by simpa using gap_le 1,?_,?_⟩
  · unfold loss
    apply le_trans _ (avg_const 1 (10*1)).le
    apply avg_mono
    intro x
    have h := gap_le 1
    have hl := (abs_le.mp (score_abs 1 x)).1
    norm_num at h hl
    exact max_le (by linarith only [h,hl]) (by norm_num)
  unfold spread
  apply le_trans _ (avg_const 1 _).le
  apply avg_mono
  intro x
  have hw : 1 ≤ width C := by unfold width;linarith only [hc]
  rw [one_pow,mul_one,←sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  exact (score_abs 1 x).trans (by simpa)

theorem progression (hc : 1 ≤ C) (hd : Domination C)
    (hp : Params C ε L) (k : ℕ) :
    Control C (L^k) ((1-ε)^k*(L:ℝ)^k) := by
  induction k with
  | zero => simpa using initial hc
  | succ k ih =>
    rw [pow_succ',pow_succ',pow_succ']
    convert contract hc hd hp ih using 1
    ring

private theorem power_scale (hL : 2 ≤ L) (hr : 1/2 ≤ r) (hr' : r < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ k : ℕ, (L^k)^4 ≤ n ∧ 1 ≤ r^k*(L:ℝ)^k ∧
      r^k*(n:ℝ)^δ ≤ 2 := by
  let A := L^4
  have hA : 1 < A := one_lt_pow₀ (show 1 < L from hL) (by decide)
  have ha := log_pos (show (1:ℝ)<A by exact_mod_cast hA)
  have hp : 0<r := by linarith
  let δ := -log r / log A
  have hδ : 0<δ := div_pos (neg_pos.mpr (log_neg hp hr')) ha
  refine ⟨δ,hδ,?_⟩
  intro n hn
  let k := Nat.log A n
  have h₁ : A^k ≤ n := Nat.pow_log_le_self A (by omega)
  have h₂ : n < A^(k+1) := Nat.lt_pow_succ_log_self hA n
  refine ⟨k,?_,?_,?_⟩
  · rw [←pow_mul,mul_comm k,pow_mul]
    exact h₁
  · rw [←mul_pow]
    apply one_le_pow₀
    have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
    linarith only [mul_le_mul hr hl (by norm_num : (0:ℝ)≤2) hp.le]
  have h₀ : 0 < A := by omega
  have hh : log n ≤ ((k:ℝ)+1)*log A := by
    have h := log_le_log (show (0:ℝ)<n by positivity) (Nat.cast_le (α:=ℝ) |>.mpr h₂.le)
    rw [Nat.cast_pow,log_pow,Nat.cast_add,Nat.cast_one] at h
    exact h
  have he : δ*log A = -log r := div_mul_cancel₀ _ ha.ne'
  have hu : r^(k+1)*(n:ℝ)^δ ≤ 1 := by
    rw [←log_le_log_iff (by positivity) (by norm_num),log_one,log_mul (by positivity)
      (by positivity),log_pow,log_rpow (by positivity)]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hh hδ.le,congrArg (fun x => ((k:ℝ)+1)*x) he]
  apply le_of_mul_le_mul_left _ hp
  rw [pow_succ'] at hu
  linarith only [hr,hu]

theorem scale (hc : 1 ≤ C) (hd : Domination C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ (m : ℕ) (u : ℝ), 1 ≤ m ∧ m^4 ≤ n ∧ 0 < u ∧ u ≤ 1 ∧ 1 ≤ u*m ∧
      u*(n:ℝ)^δ ≤ 2 ∧ Control C m (u*m) := by
  obtain ⟨ε,L,hp⟩ := params hc
  have hl := hp.size
  have he := hp.small
  have he' := hp.pos
  have hr : 0 < 1-ε := by linarith
  obtain ⟨δ,hδ,h⟩ := power_scale hl (by linarith : (1:ℝ)/2 ≤ 1-ε) (by linarith)
  refine ⟨δ,hδ,?_⟩
  intro n hn
  obtain ⟨k,h₁,h₂,h₃⟩ := h n hn
  refine ⟨L^k,(1-ε)^k,one_le_pow₀ (by omega),h₁,by positivity,
    pow_le_one₀ hr.le (by linarith),by push_cast;exact h₂,h₃,?_⟩
  rw [Nat.cast_pow]
  exact progression hc hd hp k

theorem leftover {u : ℝ} (hm : 1 ≤ m) (hn : m^4 ≤ n)
    (hu : 0 ≤ u) (h₀ : 1 ≤ u*m) : (m:ℝ) ≤ u*n := by
  have h₁ : (m:ℝ)^2 ≤ n := by
    exact_mod_cast (Nat.pow_le_pow_right hm (by decide : 2≤4)).trans hn
  linarith only [mul_le_mul_of_nonneg_left h₁ hu,
    mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg (α:=ℝ) m)]

theorem scale_bound {u : ℝ} (hm : 1 ≤ m) (hn : m^4 ≤ n)
    (hu : 0 ≤ u) (h₀ : 1 ≤ u*m) (hs : Control C m (u*m)) :
    gap n ≤ 2*u*n := by
  have h : (n/m:ℕ)*m+n%m=n := by rw [mul_comm,add_comm,Nat.mod_add_div]
  have h' := subadd (n/m*m) (n%m)
  rw [h] at h'
  have h₁ := (multiple (n/m) m).trans
    (mul_le_mul_of_nonneg_left hs.bias (Nat.cast_nonneg _))
  have h₂ : (↑(n/m:ℕ):ℝ)*m ≤ n := by exact_mod_cast (Nat.div_mul_le_self n m)
  have h₃ : (↑(n%m:ℕ):ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt n hm).le
  linarith only [h',h₁,mul_le_mul_of_nonneg_left h₂ hu,h₃,gap_le (n%m),
    leftover hm hn hu h₀]

theorem rate (hc : 1 ≤ C) (h : Domination C) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      mean n ≤ μ*n + K*(n:ℝ)^(1-δ) := by
  obtain ⟨δ,hδ,h⟩ := scale hc h
  refine ⟨δ,4,hδ,by norm_num,?_⟩
  intro n hn
  obtain ⟨m,u,hm,hl,hu,_,h₀,h₁,hs⟩ := h n hn
  have he := scale_bound hm hl hu.le h₀ hs
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have ht : 2*u*n ≤ 4*(n:ℝ)^(1-δ) := by
    rw [rpow_sub hp,rpow_one,←mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h₁ hp.le]
  unfold gap at he
  linarith only [he,ht]

#print axioms rate
end Bounds.BasinMean
