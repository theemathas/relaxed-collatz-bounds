import Bounds.DensityStage
import Bounds.DensityParity

/-! A finite bad-set estimate for an ordinary prefix with a quadratic
ending. The coefficient C can be any real number strictly larger than
3 / log(4/3) for the ordinary strategy. -/

noncomputable section
namespace Bounds.Density
open RelaxedCollatz Real Finset

/-- Benchmark measured per natural logarithm. -/
def benchmark : ℝ := 3 / log (4/3)

theorem log_four_thirds : log (4/3) = 2*log 2 - log 3 := by
  rw [log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,log_pow]
  norm_num

theorem benchmark_pos : 0 < benchmark :=
  div_pos (by norm_num) (log_pos (by norm_num))

def drift (p : ℝ) : ℝ := log 2 - p * log 3

theorem choose_margin {C : ℝ} (hc : benchmark < C) :
    ∃ δ : ℝ, 0 < δ ∧ 1+(1+δ)/2 ≤ C*drift ((1+δ)/2) := by
  have h0 := benchmark_pos.trans hc
  have h1 : 3 < C * log (4/3) :=
    (div_lt_iff₀ (log_pos (by norm_num : (1:ℝ)<4/3))).mp hc
  have h2 : 0 < 1+C*log 3 := by have := log_pos (by norm_num : (1:ℝ)<3); positivity
  let δ := (C * log (4/3) - 3) / (1+C*log 3)
  have h3 : δ*(1+C*log 3) = C*log (4/3)-3 := div_mul_cancel₀ _ h2.ne'
  refine ⟨δ, div_pos (by linarith) h2, ?_⟩
  rw [log_four_thirds] at h3
  unfold drift
  linarith only [h3]

/-- This estimate is independent of the strategy that supplied the path. -/
theorem block_of_trace {x a b y e h : ℕ} {ordinary : Bool} {C p : ℝ}
    (q : Trace x a b y e) (he : ordinary → e = 0)
    (ha : (a:ℝ) ≤ p*b) (hh : b ≤ h) (hsmall : a < 2^h)
    (hc : 0 < C) (hp : 1+p ≤ C*drift p) (hb : C*log 2 ≤ b) :
    Block ordinary C (2^h) x := by
  have ht : (a:ℝ)+b ≤ C*(-log (slope a b)) := by
    have h' : 0 ≤ log 3 := log_nonneg (by norm_num)
    rw [slope_log]
    unfold drift at hp
    linarith only [ha,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) b),
      mul_le_mul_of_nonneg_left ha (mul_nonneg hc.le h')]
  have hl : log 2 ≤ -log (slope a b) :=
    le_of_mul_le_mul_left (by linarith only [hb,ht,Nat.cast_nonneg (α := ℝ) a]) hc
  obtain ⟨i,j,z,f,m,hi,hj,hf,hs⟩ := q.mark
  refine ⟨i,j,z,f,m,fun h => by have := he h; omega,?_,?_,lt_of_le_of_lt hi hsmall,?_⟩
  · apply hs.trans
    apply (log_le_log_iff (slope_pos _ _) (by norm_num : (0:ℝ)<1/2)).mp
    rw [log_div (by norm_num) (by norm_num),log_one]
    linarith
  · push_cast
    apply (slope_floor i j).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hj.trans hh))
      (slope_pos i j).le
  have h1 := log_le_log (slope_pos _ _) hs
  exact (add_le_add (Nat.cast_le.mpr hi) (Nat.cast_le.mpr hj)).trans
    (ht.trans (mul_le_mul_of_nonneg_left (neg_le_neg h1) hc.le))

theorem ups_le (h x : ℕ) : ups h x ≤ h := by
  induction h generalizing x with
  | zero => exact le_rfl
  | succ h ih =>
    rw [ups]
    split
    · exact Nat.le_succ_of_le (ih _)
    · exact Nat.succ_le_succ (ih _)

theorem ordinary_block {C δ : ℝ} {h : ℕ} (hc : 0 < C)
    (hp : 1+(1+δ)/2 ≤ C*drift ((1+δ)/2))
    (hh : C*log 2 ≤ h)
    (x : ℕ) (good : ¬ High h δ x) : Block true C (2^h) x := by
  obtain ⟨y,q⟩ := ups_trace h x
  have ha : (ups h x:ℝ) ≤ (1+δ)/2*h := by
    unfold High at good
    push Not at good
    linarith
  exact block_of_trace q (fun _ => rfl) ha le_rfl
    (lt_of_le_of_lt (ups_le h x) Nat.lt_two_pow_self) hc hp hh

theorem quadratic_finish {K : ℕ}
    (fin : ∀ x, 2 ≤ x → Within x 1 (K * (Nat.log 2 x)^2))
    (h y : ℕ) (hy : 0 < y) (hs : y < 2*2^h) :
    Within y 1 (K*h^2) := by
  by_cases e : y = 1
  · subst y
    exact ⟨0,0,.nil _,by omega⟩
  have hl : Nat.log 2 y ≤ h := by
    rw [← pow_succ'] at hs
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hy.ne' hs)
  exact (fin y (by omega)).weaken (by gcongr)

/-- Finite form with all dependencies on the block length explicit. -/
theorem ordinary_bound {C δ : ℝ} {N h K : ℕ}
    (fin : ∀ x, 2 ≤ x → Within x 1 (K * (Nat.log 2 x)^2))
    (hc : 0 < C) (hd : 0 ≤ δ) (hp : 1+(1+δ)/2 ≤ C*drift ((1+δ)/2))
    (hh : C*log 2 ≤ h) (ht : ⌊C*log N⌋₊ ≤ 2^h) :
    mass N (fun x => 0 < x ∧ ¬ TwoPart true C (K*h^2) x) ≤
      4*N*(C*log N+1)^3*exp (-(δ^2/2)*h) := by
  exact mass_twoPart hc.le (ordinary_block hc hp hh) (quadratic_finish fin h)
    (by positivity) ht (exp_pos _).le (fun M => by simpa using mass_high h M hd)

end Bounds.Density
