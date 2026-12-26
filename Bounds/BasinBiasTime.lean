import Bounds.BasinBias
import Bounds.BasinBiasError
import Bounds.RejoinRate

/-! Power-saving deviations about the exact optimal speed. -/
noncomputable section
namespace Bounds.BasinMean
open Real Density Filter
open scoped Classical

private theorem root_power (j x : ℕ) :
    (rad (2*j+1) x)^(2*j) = (log x)^(1-1/(↑(2*j+1:ℕ):ℝ)) := by
  unfold rad
  rw [←rpow_mul_natCast (log_nat_nonneg x)]
  congr 1
  have h : (0:ℝ)<↑(2*j+1:ℕ) := by positivity
  field_simp
  push_cast
  ring

theorem tau_of_bias (h : BiasRate) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ A : ℝ, 0 < A ∧ Rare k (fun x =>
      A*(log x)^(1-1/(k:ℝ)) ≤ |(tau x:ℝ)-speed*log x|) := by
  obtain ⟨j,hj,K,hK,hw⟩ := accurate_of_bias h
  obtain ⟨B,hb,hm⟩ := margins hK
  obtain ⟨L,fin⟩ := quadratic_within
  let k := 2*j+1
  have hk : 0<k := by unfold k;omega
  have hs := speed_pos
  have hp := allowance_pos hb L
  have hs' : 0 < speed+1 := by positivity
  have hr := rad_tendsto hk
  refine ⟨k,hk,(allowance B L+1)*2^(2*j),by positivity,
    rare_of_large hk (by norm_num : (0:ℝ)<1/4) ?_⟩
  filter_upwards [hr.eventually hw,hr.eventually hm,
    hr.eventually (eventually_ge_atTop ((speed+1)*log 2)),
    hr.eventually (eventually_ge_atTop 1),buffer_large hk hs',
    absorb_transfer hk hs'.le (by norm_num : (0:ℝ)<1/4)] with N hw' hm' hl hu hbuf htr
  let u := rad k N
  let H := windowSize j u
  let T := ⌊(speed+1)*log N⌋₊
  have hT : T ≤ 2^H := hbuf _ H le_rfl (sufficient_length hj hu hl).1
  apply le_trans (b:=mass N (Hit (Bad K u H) T (2^H)))
  · apply mass_mono le_rfl
    rintro x hx ⟨hlog,herr⟩
    by_contra good
    have hx' : 0<x := by
      by_contra! hz
      have hn : 1 ≤ log N := hu.trans (rad_le_log hk hu)
      rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,log_zero] at hlog
      linarith
    have he := limit_error hj hu hl hK hb hm' fin hT hx' hx (rad_pow hk N) good
    have hh := pow_le_pow_left₀ (rad_nonneg k N) (rad_compare hk hlog) (2*j)
    rw [mul_pow] at hh
    have ht : 0 < allowance B L+1 := by positivity
    have hp' : 0 < (rad k N)^(2*j) := pow_pos (zero_lt_one.trans_le hu) _
    rw [←root_power j x] at herr
    linarith only [he,herr,hp',mul_le_mul_of_nonneg_left hh ht.le]
  apply le_trans (mass_hit (by positivity) hT (exp_pos _).le hw')
  apply le_trans _ (htr (speed+1) (-(1/2)*u) hs'.le le_rfl (by norm_num [u]))
  have ht : (T:ℝ) ≤ (speed+1)*log N :=
    Nat.floor_le (mul_nonneg hs'.le (log_nat_nonneg N))
  gcongr

theorem tau_of_averaged (h : Averaged) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ A : ℝ, 0 < A ∧ Rare k (fun x =>
      A*(log x)^(1-1/(k:ℝ)) ≤ |(tau x:ℝ)-speed*log x|) :=
  tau_of_bias (rates h)

/-- A stretched-exponential exceptional proportion and sublinear
error for the optimal raw time. -/
theorem tau_rate :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ A : ℝ, 0 < A ∧ Rare k (fun x =>
      A*(log x)^(1-1/(k:ℝ)) ≤ |(tau x:ℝ)-speed*log x|) :=
  tau_of_bias Rejoin.bias

theorem prefix_rate :
    ∃ C η A : ℝ, 1 ≤ C ∧ 0 < η ∧ 0 < A ∧ ∀ n : ℕ, 1 ≤ n →
    mass (2^n) (fun x => A*(n:ℝ)^(1-η) ≤ |(best n x:ℝ)-μ*n|) ≤
      2^n*((1+C)*exp (-(n:ℝ)^(1/4:ℝ))) :=
  score_tail Rejoin.bias

/-- Uniform on every extension of a fixed low-bit prefix. -/
theorem restart_rate :
    ∃ C η A : ℝ, 1 ≤ C ∧ 0 < η ∧ 0 < A ∧ ∀ n : ℕ, 1 ≤ n → ∀ i d : ℕ, d < 2^i →
    mass (2^n) (fun x => A*(n:ℝ)^(1-η) ≤ |inc i n d x|) ≤
      2^n*((1+C)*exp (-(n:ℝ)^(1/4:ℝ))) :=
  restart_tail Rejoin.bias

#print axioms restart_rate
#print axioms tau_rate
#print axioms prefix_rate
end Bounds.BasinMean
