import Bounds.LadderTrackLaw
import Bounds.LadderNormalCLT

/-!
# One Gaussian fluctuation shared by all subpower targets

For any fixed accuracy, choose a fixed lower threshold and a small
power of the starting range. The same approximation works for every
real threshold between them, with one exceptional set.
-/

noncomputable section
namespace Bounds.Track
open Real Density Finset Variable Plan Filter
open scoped Classical Topology

variable {u z N x : ℕ} {A δ c : ℝ}

theorem tight (hδ : 0<δ) :
    ∃ u : ℕ, ∃ A : ℝ, 0<A ∧
      ∀ᶠ z : ℕ in atTop, ∀ N : ℕ, 10*z ≤ log N →
        mass N (Fails u z A) ≤ N*δ := by
  obtain ⟨C,a,K,hc,ha,hK,h⟩ := terminal
  have hs : Tendsto (fun u : ℕ => 2*(K*exp (-a*u))) atTop (𝓝 0) := by
    have h₁ := tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ) |>.const_mul_atTop_of_neg (neg_neg_of_pos ha))
    simpa only [Function.comp_def,mul_zero] using
      ((h₁.const_mul K).const_mul 2)
  obtain ⟨u,hu,he⟩ := ((eventually_ge_atTop 1).and
    (hs.eventually (gt_mem_nhds (half_pos hδ)))).exists
  have ht : Tendsto (fun z : ℕ => (3:ℝ)/z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨u,_,factor_pos hc u,?_⟩
  filter_upwards [h,ht.eventually (gt_mem_nhds (half_pos hδ))] with z hz hh N hn
  apply (hz u N hu hn).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change 2*(K*exp (-a*u)) < δ/2 at he
  change 3/(z:ℝ) < δ/2 at hh
  linarith only [he,hh]

def Follows (u : ℕ) (c δ : ℝ) (N x : ℕ) :=
  ∀ y : ℝ, (2:ℝ)^u ≤ y → log y ≤ c*log N →
    ∃ t : ℕ, Cross y x t ∧ |(score 1 x:ℝ)-t-rate*log y| ≤ δ*√(log N)

theorem follows (h : Near u z A x) (h₀ : 0<A) (hd : 0<δ)
    (hl : 2*c*log N ≤ z) (hu : (z:ℝ) ≤ 4*c*log N)
    (hc : c ≤ δ^2/(4*A^2)) : Follows u c δ N x := by
  intro y hy hy'
  have hp : 0<y := lt_of_lt_of_le (by positivity) hy
  have hm : y ≤ (2:ℝ)^z := by
    rw [←log_le_log_iff hp (by positivity),log_pow]
    linarith only [hl,hy',mul_le_mul_of_nonneg_left Clock.log2_bounds.1 (Nat.cast_nonneg z)]
  obtain ⟨t,ht,he⟩ := h y hy hm
  refine ⟨_,ht,he.trans ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (log_nat_nonneg N)]
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg A),
    mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hc) (log_nat_nonneg N)]

theorem scale (hδ : 0<δ) :
    ∃ u : ℕ, ∃ c : ℝ, 0<c ∧
      ∀ᶠ N : ℕ in atTop,
        mass N (fun x => ¬Follows u c δ N x) ≤ N*δ := by
  obtain ⟨u,A,ha,h⟩ := tight hδ
  let c := min (1/50) (δ^2/(4*A^2))
  have hc : 0<c := by unfold c;positivity
  have ht : Tendsto (fun n : ℕ => 2*c*log n) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  refine ⟨u,c,hc,?_⟩
  obtain ⟨Z,hZ⟩ := eventually_atTop.1 h
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (Z:ℝ))] with N hn hh
  let z := ⌊2*c*log N⌋₊+1
  change 1 ≤ 2*c*log N at hn
  change (Z:ℝ) ≤ 2*c*log N at hh
  have hl : 2*c*log N ≤ z := by
    unfold z
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hu : (z:ℝ) ≤ 4*c*log N := by
    unfold z
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hn,Nat.floor_le (by linarith only [hn] : 0≤2*c*log N)]
  have h₁ : Z≤z := by exact_mod_cast hh.trans hl
  have h₂ : 10*z ≤ log N := by
    linarith only [hu,mul_le_mul_of_nonneg_right
      (show c≤1/50 from min_le_left ..) (log_nat_nonneg N),log_nat_nonneg N]
  apply le_trans (mass_mono le_rfl ?_) (hZ z h₁ N h₂)
  intro x _ hx he
  exact hx (follows he ha hδ hl hu (min_le_right ..))

#print axioms scale
end Bounds.Track
