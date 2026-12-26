import Bounds.LadderTallyBound
import Bounds.EntropyIndividual

/-!
# A joint normal law for up counts and halving counts

The limiting covariance has rank one. Every choice of operation weights
with nonzero Gaussian scale gives the same standardized law. The
orthogonal linear combination has bounded mean absolute deviation.
-/

noncomputable section
namespace Bounds.Tally
open Real Density Plan Variable Finset Filter Normal ProbabilityTheory
open scoped Classical Topology

variable {U D : ℕ → ℕ} {R : ℕ} {C J u v : ℝ}

def scale (u v : ℝ) := weight u v / log 6

def Z (U D : ℕ → ℕ) (u v : ℝ) (N i : ℕ) :=
  (cost U D u v i-center u v*log N)/(scale u v*√(log N))

theorem delta (p : Played R U D) (hw : weight u v≠0) {N : ℕ}
    (hn : 0<log N) (i : ℕ) :
    |normalized (duration R) N i-Z U D u v N i| =
      |(u-v)/weight u v| * |error U D N i| / √(log N) := by
  have hp : 0 < log 6 := log_pos (by norm_num)
  have h : normalized (duration R) N i-Z U D u v N i =
      -((u-v)/weight u v*error U D N i/√(log N)) := by
    have hs := sqrt_pos.mpr hn
    unfold normalized Z scale
    field_simp
    linarith only [identity p N i u v]
  rw [h,abs_neg,abs_div,abs_mul,abs_of_nonneg (sqrt_nonneg _)]

theorem clt (p : Played R U D) (hw : weight u v≠0)
    (hc : CLT (duration R))
    (h : ∀ N : ℕ, (∑ i ∈ range N, |error U D N i|) ≤ N*J) :
    ArrayCLT (Z U D u v) := by
  apply hc.array.near
  have hl : Tendsto (fun N : ℕ => (|(u-v)/weight u v| * J)/√(log N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop root_log
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · exact Eventually.of_forall fun _ => div_nonneg
      (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
  filter_upwards [eventually_ge_atTop 2] with N hn
  have hp : 0<log N := log_pos (by exact_mod_cast (show 1<N by omega))
  simp_rw [delta p hw hp]
  rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0<N)),←Finset.sum_div,←mul_sum,
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  exact (mul_le_mul_of_nonneg_left (h N)
    (abs_nonneg ((u-v)/weight u v))).trans_eq (by ring)

theorem bounded (h : ∀ N : ℕ, (∑ i ∈ range N, |error U D N i|) ≤ N*J)
    (p : Played R U D) (hz : weight u v=0) (N : ℕ) :
    (∑ i ∈ range N, |cost U D u v i-center u v*log N|) ≤ N*(|u-v| * J/log 6) := by
  have hp : 0<log 6 := log_pos (by norm_num)
  rw [←mul_div_assoc,le_div_iff₀ hp,mul_comm _ (log 6),mul_sum]
  have hh (i : ℕ) : log 6*|cost U D u v i-center u v*log N| =
      |u-v| * |error U D N i| := by
    rw [←abs_of_pos hp,←abs_mul,identity p N i u v,hz,zero_mul,zero_add,abs_mul]
  simp_rw [hh,←mul_sum]
  exact (mul_le_mul_of_nonneg_left (h N) (abs_nonneg (u-v))).trans_eq (by ring)

def Joint (R : ℕ) (C J : ℝ) : Prop :=
  0<R ∧ 0<C ∧ 0<J ∧ Policy R C ∧ (∃ U D, Played R U D) ∧
  ∀ U D, Played R U D → ∀ u v : ℝ,
    (∀ N : ℕ, |(∑ i ∈ range N, cost U D u v i)-N*(center u v*log N)| ≤
      N*((|weight u v| * C+|u-v| * J)/log 6)) ∧
    (weight u v=0 → ∀ N : ℕ,
      (∑ i ∈ range N, |cost U D u v i-center u v*log N|) ≤ N*(|u-v| * J/log 6)) ∧
    (weight u v≠0 → ArrayCLT (Z U D u v))

theorem joint : ∃ R C J, Joint R C J := by
  obtain ⟨R,C,hr,hc,h,_,hd⟩ := Normal.gaussian
  obtain ⟨M,hm,hM⟩ := mean_bound hr h hc
  refine ⟨R,C,M+2,hr,hc,by positivity,h,exists_play R,?_⟩
  intro U D p u v
  have hh := control (hM _ _ p)
  exact ⟨avg p h hh u v,fun hz => bounded hh p hz,fun hw => clt p hw hd hh⟩

theorem Joint.cdf (h : Joint R C J) (p : Played R U D)
    (hw : weight u v≠0) (t : ℝ) :
    Tendsto (fun N : ℕ => mass N (fun i => Z U D u v N i ≤ t) / N) atTop
      (𝓝 ((gaussianReal 0 variance).real (Set.Iic t))) :=
  ((h.2.2.2.2.2 U D p u v).2.2 hw).cdf t

#print axioms clt
#print axioms joint
end Bounds.Tally
