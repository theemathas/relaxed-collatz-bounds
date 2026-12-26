import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Matching the phases of two Syracuse horizons

The logarithmic drift is incommensurable with log 2. A bounded
adjustment of the number of odd steps and of the clock shift can
therefore match the two logarithmic endpoints to any fixed tolerance.
-/
noncomputable section
namespace Bounds.Basin
open Real

def drift : ℝ := 2*log 2-log 3

theorem drift_bounds : 1/4 ≤ drift ∧ drift ≤ log 2 := by
  have hh := log_le_sub_one_of_pos (show (0:ℝ) < 3/2^2 by norm_num)
  rw [log_div (by norm_num) (by norm_num),log_pow] at hh
  push_cast at hh
  unfold drift
  exact ⟨by linarith only [hh],by
    linarith only [log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤3)]⟩

theorem drift_pos : 0 < drift := lt_of_lt_of_le (by norm_num) drift_bounds.1

theorem two_pos : 0 < log 2 := drift_pos.trans_le drift_bounds.2

private theorem phase_ne (a b : ℕ) (ha : 0 < a) : (a:ℝ)*drift ≠ b*log 2 := by
  intro he
  have hh : (2:ℝ)^(2*a) = 2^b*3^a := by
    apply log_injOn_pos (by simp) (by simp)
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    push_cast
    unfold drift at he
    linarith only [he]
  have hn : (2:ℕ)^(2*a)=2^b*3^a := by exact_mod_cast hh
  apply (by decide : ¬ (3:ℕ) ∣ 2)
  apply Nat.prime_three.dvd_of_dvd_pow (n:=2*a)
  rw [hn]
  exact dvd_mul_of_dvd_right (dvd_pow_self 3 ha.ne') _

theorem phase_fraction {n : ℕ} (hn : 3 ≤ n) :
    ∃ a b : ℕ, b < a ∧ a ≤ n ∧
      |(a:ℝ)*drift-b*log 2| ≤ 1/((n:ℝ)+1) := by
  have h₀ := two_pos
  have h₁ := drift_pos
  obtain ⟨a,ha,ha',h⟩ := exists_nat_abs_mul_sub_round_le (drift/log 2) (show 0<n by omega)
  let j := round (a*(drift/log 2))
  have hj : 0 ≤ j := by
    by_contra! hneg
    have hle : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    have hh := (le_abs_self _).trans h
    change (a:ℝ)*(drift/log 2) - (j:ℝ) ≤ _ at hh
    have : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    linarith only [hh,this,hle,show (0:ℝ) < a*(drift/log 2) by positivity]
  have hj' : (j.toNat:ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg hj
  have hl : j.toNat < a := by
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    have hh := (neg_le_abs _).trans h
    change -((a:ℝ)*(drift/log 2) - (j:ℝ)) ≤ _ at hh
    have hle : 1/((n:ℝ)+1) ≤ 1/4 := by gcongr; linarith
    have h₃ : drift/log 2 ≤ 1/2 := by
      apply (div_le_iff₀ h₀).mpr
      have hu := log_le_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3≤3^2)
      rw [log_pow,log_pow] at hu
      push_cast at hu
      unfold drift
      linarith only [hu]
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [hj']
    linarith only [hh,hle,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) a),
      show (1:ℝ) ≤ a by exact_mod_cast ha]
  refine ⟨a,j.toNat,hl,ha',?_⟩
  rw [hj',show (a:ℝ)*drift - (j:ℝ)*log 2 = (a*(drift/log 2) - j)*log 2 by field_simp,
    abs_mul,abs_of_pos h₀]
  apply le_trans (mul_le_mul_of_nonneg_right h h₀.le)
  exact mul_le_of_le_one_right (by positivity)
    (by linarith only [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)])

def turns (a b : ℕ) := ⌊log 2 / |a*drift-b*log 2|⌋₊

private theorem bounded_phase {ε : ℝ} {a b K : ℕ} (ha : 0 < a)
    (hle : |a*drift-b*log 2| ≤ ε) (hK : turns a b*a + turns a b*b + 1 ≤ K) :
    ∀ z : ℝ, 0 ≤ z → z ≤ drift →
      ∃ a b c : ℕ, a ≤ K ∧ b ≤ K ∧ c ≤ K ∧
        |z-a*drift-((b:ℝ)-c)*log 2| ≤ ε := by
  have hp := abs_pos.mpr (sub_ne_zero.mpr (phase_ne a b ha))
  let h := a*drift-b*log 2
  let J := ⌊log 2 / |h|⌋₊
  have hh (w : ℝ) (hw : 0 ≤ w) (hu : w ≤ log 2) :
      ∃ j : ℕ, j ≤ J ∧ |w-j*abs h| ≤ ε := by
    refine ⟨⌊w/|h|⌋₊,Nat.floor_mono (div_le_div_of_nonneg_right hu hp.le),?_⟩
    have hh := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hw hp.le))
    have hh' := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (w/|h|))
    change |h| ≤ ε at hle
    rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    linarith only [hh',hle]
  change J*a+J*b+1 ≤ K at hK
  intro z h₁ h₂
  have hz := h₂.trans drift_bounds.2
  rcases le_total 0 h with h'|h'
  · obtain ⟨j,hj,hj'⟩ := hh z h₁ hz
    rw [abs_of_nonneg h'] at hj'
    have := Nat.mul_le_mul_right a hj
    have := Nat.mul_le_mul_right b hj
    refine ⟨j*a,0,j*b,by omega,by omega,by omega,?_⟩
    push_cast
    convert hj' using 2
    unfold h
    ring
  obtain ⟨j,hj,hj'⟩ := hh (log 2-z) (sub_nonneg.mpr hz) (sub_le_self _ h₁)
  rw [abs_of_nonpos h'] at hj'
  have := Nat.mul_le_mul_right a hj
  have := Nat.mul_le_mul_right b hj
  refine ⟨j*a,1,j*b,by omega,by omega,by omega,?_⟩
  push_cast
  rw [←abs_neg]
  convert hj' using 2
  unfold h
  ring

def Matched (K : ℕ) (ε : ℝ) :=
  ∀ d : ℕ, 2*K ≤ d → ∀ z : ℝ, 0 ≤ z → z ≤ (d:ℝ)/10 →
    ∃ D u v : ℕ, d ≤ D ∧ D ≤ 2*d ∧ u ≤ K ∧ v ≤ K ∧
      |z-((D:ℝ)-d)*drift-((u:ℝ)-v)*log 2| ≤ ε

theorem phase_from {ε : ℝ} {a b K : ℕ} (ha : 0 < a)
    (hle : |a*drift-b*log 2| ≤ ε) (h : turns a b*a + turns a b*b + 1 ≤ K) :
    Matched K ε := by
  have hK := bounded_phase ha hle h
  intro d hd z hz hz'
  let k := ⌊z/drift⌋₊
  have hk : (k:ℝ)*drift ≤ z :=
    (le_div_iff₀ drift_pos).mp (Nat.floor_le (div_nonneg hz drift_pos.le))
  have hk' := (div_lt_iff₀ drift_pos).mp (Nat.lt_floor_add_one (z/drift))
  have hl : 2*k ≤ d := by
    have : 2*(k:ℝ) ≤ d := by
      linarith only [mul_le_mul_of_nonneg_left drift_bounds.1 (Nat.cast_nonneg (α:=ℝ) k),hk,hz',
        Nat.cast_nonneg (α:=ℝ) d]
    exact_mod_cast this
  obtain ⟨a,b,c,ha,hb,hc,h⟩ := hK (z-k*drift) (by linarith only [hk])
    (by unfold k;linarith only [hk'])
  refine ⟨d+k+a,b,c,by omega,by omega,hb,hc,?_⟩
  push_cast
  convert h using 2
  ring

theorem match_phase {ε : ℝ} (he : 0 < ε) : ∃ K : ℕ, Matched K ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  obtain ⟨a,b,ha,_,h⟩ := phase_fraction (show 3 ≤ n+3 by omega)
  have h' : 1/((↑(n+3:ℕ):ℝ)+1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith only [he,(div_lt_iff₀ he).mp hn]
  exact ⟨_,phase_from (Nat.zero_lt_of_lt ha) (h.trans h') le_rfl⟩

end Bounds.Basin
