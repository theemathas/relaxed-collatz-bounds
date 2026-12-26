import Bounds.TubeCurve
import Bounds.BasinTubeUniform
import Bounds.LadderTubeUpper

/-! Exponentially many paths of finite-horizon optima stay close to
any prescribed curve of increments in [0, μ]. Constant slopes give
a matching upper exponent, after any number of fixed low bits. -/
noncomputable section
namespace Bounds.Tube
open Density BasinMean Real Filter Finset

variable {p ε : ℝ}

lemma uniform (he : 0<ε) :
    ∃ m : ℕ, 0<m ∧ ∀ p : ℝ, 0 ≤ p → p ≤ μ → Block p (envelope p-ε) m := by
  obtain ⟨Q,hQ⟩ := exists_nat_gt (log 2/(ε/2))
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hv : (0:ℝ) < Q := lt_trans (by positivity) hQ
  have hv' : 0 < Q := by exact_mod_cast hv
  rw [div_lt_iff₀ (half_pos he)] at hQ
  let δ := 1/(20*Q:ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (uniform_band (by unfold δ; positivity : 0<δ) (half_pos he))
  obtain ⟨h,hs,hh,hn⟩ := (corrective.and
    ((eventually_ge_atTop 20).and (eventually_ge_atTop N))).exists
  refine ⟨Q*h+h,by omega,?_⟩
  intro p hp hu
  refine block hp (hu.trans μ_half) he hh hs ?_ ?_
    (hN (Q*h) (hn.trans (Nat.le_mul_of_pos_left h hv')) p hp hu)
  · push_cast
    rw [sub_sub_cancel]
    unfold δ
    exact le_of_eq (by field_simp)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hQ.le (Nat.cast_nonneg (α:=ℝ) h)]

/-- Uniform even when the increments or the prefix vary with n. -/
theorem curved (he : 0<ε) :
    ∃ W : ℝ, 0<W ∧ ∀ p : ℕ → ℝ, (∀ j, 0 ≤ p j ∧ p j ≤ μ) →
      ∀ i d n : ℕ, d < 2^i →
        (2:ℝ)^n * exp ((∑ j ∈ range n, envelope (p j)) - n*ε) ≤
          mass (2^n) (fun x => ∀ k ≤ n,
            |(BasinMean.count i k d x:ℝ) - ∑ j ∈ range k, p j| ≤ W) := by
  obtain ⟨m,hm,hb⟩ := uniform he
  refine ⟨m+1,by positivity,?_⟩
  intro p hp i d n hd
  apply le_trans (concatenate he (show Safe p from hp) hm hb hd (by norm_num : (-1:ℝ)≤0) le_rfl n)
  apply mass_mono le_rfl
  intro x _ hx k hk
  simpa only [zero_add] using hx k hk

def massAt (p W : ℝ) (i d n : ℕ) :=
  mass (2^n) (fun x => ∀ k ≤ n, |(BasinMean.count i k d x:ℝ)-p*k| ≤ W)

theorem straight (he : 0<ε) :
    ∃ W : ℝ, 0<W ∧ ∀ p : ℝ, 0≤p → p≤μ →
      (∀ i d n : ℕ, d<2^i →
        (2:ℝ)^n * exp (n*(envelope p-ε)) ≤ massAt p W i d n) ∧
      (∀ V : ℝ, ∀ᶠ n : ℕ in atTop, ∀ i d : ℕ, d<2^i →
        massAt p V i d n ≤ (2:ℝ)^n * exp (n*(envelope p+ε))) := by
  obtain ⟨m,hm,hb⟩ := uniform he
  refine ⟨m+1,by positivity,?_⟩
  intro p hp hu
  constructor
  · intro i d n hd
    have h₁ : p ≤ 1 := hu.trans (μ_half.trans (by norm_num))
    have h₂ := sub_nonpos.mpr ((envelope_nonpos hp).trans he.le)
    apply le_trans (chain hp h₁ h₂ hm (hb p hp hu) hd (by norm_num : (-1:ℝ)≤0) le_rfl n)
    apply mass_mono le_rfl
    intro x _ hx k hk
    simpa only [delta,zero_add] using hx k hk
  intro V
  filter_upwards [tube_upper hp he V] with n h i d hd
  apply le_trans _ (h i d hd)
  apply mass_mono le_rfl
  intro x _ hx
  linarith only [(abs_le.mp (hx n le_rfl)).2]

#print axioms curved
#print axioms straight
end Bounds.Tube
