import Bounds.BasinBiasMargins

/-! Control the total error on any start missing the bad windows. -/
noncomputable section
namespace Bounds.BasinMean
open RelaxedCollatz Real Density Filter
open scoped Classical

variable {j x N L : ℕ} {B K u : ℝ}

theorem sufficient_length (hj : 4 ≤ j) (hu : 1 ≤ u)
    (hu' : (speed+1)*log 2 ≤ u) :
    u ≤ windowSize j u ∧ speed*log 2 ≤ 1/u*windowSize j u := by
  have hp := zero_lt_one.trans_le hu
  have h₂ : u^2 ≤ windowSize j u := by
    apply (pow_le_pow_right₀ hu (show 2 ≤ j by omega)).trans
    linarith only [(window_bounds hu j).1,show 0 < u^j by positivity]
  refine ⟨(by nlinarith),?_⟩
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hp]
  have hs : speed*log 2 ≤ u := by linarith only [hu',log_pos (show (1:ℝ)<2 by norm_num)]
  exact (mul_le_mul_of_nonneg_right hs hp.le).trans (by simpa [sq] using h₂)

def allowance (B : ℝ) (L : ℕ) : ℝ := B + 441*L + 22*speed*log 2

theorem allowance_pos (hb : 0<B) (L : ℕ) : 0<allowance B L := by
  unfold allowance
  have h := speed_pos
  have h₂ := log_pos (show (1:ℝ)<2 by norm_num)
  positivity

theorem limit_error (hj : 4 ≤ j) (hu : 1 ≤ u)
    (hu' : (speed+1)*log 2 ≤ u) (hk : 0<K) (hb : 0<B) (hm : Margins K B u)
    (fin : ∀ x, 2 ≤ x → Within x 1 (L*(Nat.log 2 x)^2))
    (hT : ⌊(speed+1)*log N⌋₊ ≤ 2^(windowSize j u))
    (hx : 0<x) (hn : x<N) (hr : u^(2*j+1) = log N)
    (good : ¬ Hit (Bad K u (windowSize j u)) ⌊(speed+1)*log N⌋₊ (2^(windowSize j u)) x) :
    |(tau x:ℝ)-speed*log x| ≤ allowance B L*u^(2*j) := by
  have hs := speed_pos
  have hp := zero_lt_one.trans_le hu
  have h₂ := log_pos (show (1:ℝ)<2 by norm_num)
  let h := windowSize j u
  have hl := (window_bounds hu j).2
  obtain ⟨ha,hb'⟩ := sufficient_length hj hu hu'
  have hp' : 0 < h := Nat.cast_pos (α:=ℝ) |>.mp (hp.trans_le ha)
  have hlog := log_le_log (show (0:ℝ)<x by positivity) (Nat.cast_le.mpr hn.le)
  have ht := Nat.floor_mono (mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ speed+1 by positivity))
  have hupp := time_upper fin hp hb hm (hu'.trans ha) hx ht hT good
  have hlow := time_lower hp hk hb hm hb' hp' hx ht good
  have hw : B/u*log x ≤ B*u^(2*j) := by
    apply (mul_le_mul_of_nonneg_left hlog (show 0 ≤ B/u by positivity)).trans
    rw [←hr,pow_succ]
    apply le_of_eq
    field_simp
  have hq : (h:ℝ)^2 ≤ 441*u^(2*j) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) h) hl 2).trans
    rw [mul_comm 2 j,pow_mul]
    exact le_of_eq (by ring)
  have hz : speed*((h:ℝ)+1)*log 2 ≤ 22*speed*log 2*u^(2*j) := by
    have hh : (h:ℝ)+1 ≤ 22*u^(2*j) := by
      have hh' : (h:ℝ) ≤ 21*u^j := hl
      linarith only [hh',one_le_pow₀ (n:=j) hu,pow_le_pow_right₀ hu (show j ≤ 2*j by omega)]
    linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hs.le h₂.le)]
  apply abs_le.mpr
  unfold allowance
  constructor
  · have h₁ : 0 ≤ B/u*((h:ℝ)+1)*log 2 := by positivity
    linarith only [hlow,hw,hz,h₁,show 0 ≤ L*u^(2*j) by positivity]
  linarith only [hupp,hw,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℝ) L),
    show 0 ≤ speed*log 2*u^(2*j) by positivity]

#print axioms limit_error
end Bounds.BasinMean
