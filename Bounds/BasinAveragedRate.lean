import Bounds.BasinAveragedScheme

/-!
# A power saving for the mean and every conditional mean

The comparison is needed only at two fixed cut fractions.
The saving exponent is positive, with no numerical optimization.
-/
noncomputable section
namespace Bounds.BasinMean
open Real Density
open scoped Classical

variable {C ε : ℝ} {L : ℕ}

theorem Scheme.iterate (p : Scheme C ε L) (k : ℕ) :
    State C (L^k) ((1-ε)^k*(L:ℝ)^k) := by
  induction k with
  | zero => simpa using initial_state p.c 1
  | succ k ih =>
    have hl := p.size
    have he : 1/2 ≤ 1-ε := by linarith only [p.small]
    have h₁ : 1 ≤ (1-ε)*(L:ℝ) := by
      have h₂ : (2:ℝ) ≤ L := by exact_mod_cast hl
      linarith only [mul_le_mul he h₂ (by norm_num) (by linarith)]
    have hD : 1 ≤ (1-ε)^k*(L:ℝ)^k := by rw [←mul_pow];exact one_le_pow₀ h₁
    rw [pow_succ',pow_succ',pow_succ']
    convert p.step (one_le_pow₀ (by omega)) hD ih using 1
    ring

private theorem choose_exp (p : Scheme C ε L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ,
      n ≤ L^k ∧ (1-ε)^k*(L:ℝ)^k ≤ L*(n:ℝ)^(1-δ) := by
  have hl : 1 < L := p.size
  have hl' := log_pos (show (1:ℝ) < L by exact_mod_cast hl)
  have hp : 0 < 1-ε := by linarith only [p.small]
  let δ := -log (1-ε)/log L
  have hd : 0 < δ := div_pos (neg_pos.mpr (log_neg hp (by linarith only [p.e]))) hl'
  refine ⟨δ,hd,?_⟩
  intro n hn
  let k := Nat.log L n
  have hk : L^k ≤ n := Nat.pow_log_le_self L (by omega)
  have hn' : n ≤ L^(k+1) := (Nat.lt_pow_succ_log_self hl n).le
  refine ⟨k+1,hn',?_⟩
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have hh : log n ≤ ((k:ℝ)+1)*log L := by
    have h := log_le_log hx (Nat.cast_le (α:=ℝ) |>.mpr hn')
    rw [Nat.cast_pow,log_pow,Nat.cast_add,Nat.cast_one] at h
    exact h
  have he : δ*log L = -log (1-ε) := div_mul_cancel₀ _ hl'.ne'
  have hu : (1-ε)^(k+1)*(n:ℝ)^δ ≤ 1 := by
    rw [←log_le_log_iff (by positivity) (by norm_num),log_one,log_mul (by positivity)
      (by positivity),log_pow,log_rpow (by positivity)]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hh hd.le,congrArg (fun x => ((k:ℝ)+1)*x) he]
  rw [rpow_sub hx,rpow_one,←mul_div_assoc,le_div_iff₀ (by positivity)]
  have h₁ : (L:ℝ)^(k+1) ≤ L*(n:ℝ) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity)
  exact le_trans (le_of_eq (by ring))
    ((mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ (L:ℝ)^(k+1)) hu).trans h₁)

theorem rates (h : Averaged) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ i d : ℕ, d < 2^i →
      |avg n (inc i n d)| ≤ K*(n:ℝ)^(1-δ) := by
  obtain ⟨C,ε,L,p⟩ := choose_scheme h
  obtain ⟨δ,hd,hδ⟩ := choose_exp p
  have hC := zero_lt_one.trans_le p.c
  have hL := p.size
  refine ⟨δ,C*L,hd,by positivity,?_⟩
  intro n hn i d hx
  obtain ⟨k,hk,hk'⟩ := hδ n hn
  have hs := p.iterate k
  have hh := mul_le_mul_of_nonneg_left hk' hC.le
  have h₁ := le_mul_of_one_le_left (by positivity : 0 ≤ (L:ℝ)*(n:ℝ)^(1-δ)) p.c
  rw [abs_le]
  exact ⟨by linarith only [hs.drift n hk i d hx,hh],
    by linarith only [upper i n d,hs.bias n hk,hk',h₁]⟩

theorem rate_of_averaged (h : Averaged) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      mean n ≤ μ*n + K*(n:ℝ)^(1-δ) := by
  obtain ⟨δ,K,hd,hk,hδ⟩ := rates h
  refine ⟨δ,K,hd,hk,?_⟩
  intro n hn
  have ha := (abs_le.mp (hδ n hn 0 0 (by simp))).2
  rw [show inc 0 n 0 = score n from funext (inc_zero n),avg_gap,gap] at ha
  linarith only [ha]

#print axioms rate_of_averaged
end Bounds.BasinMean
