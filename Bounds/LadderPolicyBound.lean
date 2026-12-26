import Bounds.LadderPolicyScale

/-!
# Uniform bounded bias on odd inputs

A reciprocal logarithm buys enough slack for the rounding, censoring
and Fourier errors at all sufficiently large stages.
-/

noncomputable section
namespace Bounds.Plan
open Real Density Finset Clock Resample Variable Filter
open scoped Classical

variable {N M d s R : ℕ} {K : ℝ}

theorem gap (h : Clock.Step N M d s ε) (hd : 10^12 ≤ (d:ℝ)) :
    1/(1+log N)+10^6/(d:ℝ)^3 ≤ 1/(1+log M) := by
  have hp : 0 < (d:ℝ) := by linarith only [hd]
  have hl : 0 < log M := h.pos
  have hu : 0 < log N := by linarith only [hp,h.lo]
  have h₁ : 1+log M ≤ 2001*d := by
    linarith only [h.hi,h.high,h.lo,hd]
  have h₂ : 1+log N ≤ 2001*d := by linarith only [h.hi,hd]
  have h₃ : 10^6*((1+log N)*(1+log M)) ≤ 10^13*(d:ℝ)^2 := by
    linarith only [mul_le_mul h₂ h₁ (by positivity) (by positivity),sq_nonneg (d:ℝ)]
  have h₄ : (d:ℝ)/200 ≤ log N-log M := by linarith only [h.lo,h.high]
  rw [add_comm,←le_sub_iff_add_le,div_sub_div _ _ (by positivity : 1+log M ≠ 0)
    (by positivity : 1+log N ≠ 0)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hc : 10^13 ≤ ((d:ℝ)^2)/200 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hd 2]
  linarith only [h₃,mul_le_mul_of_nonneg_right h₄ (pow_nonneg hp.le 3),
    mul_le_mul_of_nonneg_right hc (sq_nonneg (d:ℝ))]

theorem bounded (R : ℕ) (hr : 1 ≤ R) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ N, |avg N R-rate*log N| ≤ K := by
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop 1).and (high_scale.eventually
      ((eventually_ge_atTop (10^12)).and (telescope R hr))))
  let f (n : ℕ) := |avg n R - rate*log n|
  let K := 5+∑ n ∈ range N₀, f n
  have hk : 5≤K := le_add_of_nonneg_right (sum_nonneg (fun _ _ => abs_nonneg _))
  have hh (N : ℕ) : f N + 1/(1+log N) ≤ K := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      have hl := log_nat_nonneg N
      have hu : 1/(1+log N) ≤ 1 :=
        div_le_self (by norm_num) (le_add_of_nonneg_right hl)
      rcases lt_or_ge N N₀ with hn|hn
      · have h₀ := single_le_sum (f:=f) (s:=range N₀)
          (fun _ _ => abs_nonneg _) (mem_range.mpr hn)
        unfold K
        linarith only [h₀,hu]
      obtain ⟨hn,hd,ht⟩ := hN₀ N hn
      let d := Resample.scale N
      have hd' : 10^12 ≤ (d:ℝ) := by exact_mod_cast hd
      have sz := sized hn (by omega)
      have hc : 10^6/(d:ℝ)^3 ≤ 1 := by
        have hp : 0 < (d:ℝ) := by linarith only [hd']
        rw [div_le_one (by positivity)]
        linarith only [pow_le_pow_left₀ (by norm_num) hd' 3]
      let A := K-1/(1+log N)-10^6/(d:ℝ)^3
      have ha : 0 ≤ A := by unfold A;linarith only [hu,hc,hk]
      have hs (s : ℕ) (h : s ∈ times d) : f (nextN N d s) ≤ A := by
        have hh := Clock.step sz (le_refl ε) h rfl
        unfold A
        linarith only [ih _ hh.lt,gap hh hd']
      have h₁ : f N ≤ A+10^6/(d:ℝ)^3 := ht N sz A ha hs
      unfold A at h₁
      linarith only [h₁]
  exact ⟨K,by linarith only [hk],fun N => le_trans
    (le_add_of_nonneg_right (by have := log_nat_nonneg N; positivity)) (hh N)⟩

#print axioms bounded
end Bounds.Plan
