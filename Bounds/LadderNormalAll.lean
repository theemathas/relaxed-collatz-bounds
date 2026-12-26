import Bounds.LadderNormalBound
import Bounds.LadderNormalEven

/-!
# Uniform Fourier approximation on all input intervals
-/

noncomputable section
namespace Bounds.Normal
open Real Finset Variable Plan Filter
open scoped Classical Topology

variable {N L M R : ℕ} {t η : ℝ}

def Local (f : ℕ → ℕ) : Prop :=
  ∀ η : ℝ, 0<η → ∀ᶠ t : ℝ in 𝓝 0, ∀ N : ℕ, 0<N →
    ‖mean f N t-model (log N) t‖ ≤ η*(1+t^2*log N)

theorem cover (hl : M ≤ L) (hu : L ≤ M+1) (hm : 0<M) (ht : |t|≤1) (hη : 0<η)
    (ht' : (122+2*V)*|t| ≤ η/8)
    (he : ‖mean (score R) L t-model (log L) t‖ ≤ η*(1+t^2*log L))
    (ho : ‖odd M R t-model (log M) t‖ ≤ η/2*(1+t^2*log M)) :
    ‖mean (score R) (L+M) t-model (log (L+M:ℕ)) t‖ ≤ η*(1+t^2*log (L+M:ℕ)) := by
  have hL := hm.trans_le hl
  let n := L+M
  let A := η*(1+t^2*log n)
  have h₁ : (L:ℝ) ≤ 2*M := by exact_mod_cast (show L≤2*M by omega)
  have hc : 0<n := by unfold n; omega
  have na : L ≤ n := by unfold n; omega
  have nb : M ≤ n := hl.trans na
  have ha : η ≤ A := by
    unfold A
    linarith only [mul_nonneg hη.le
      (mul_nonneg (sq_nonneg t) (Density.log_nat_nonneg n))]
  have hh : ‖mean (fun i => score R (2*i)) L t-model (log n) t‖ ≤ A+η/8 := by
    have h₂ := even_error hL R t
    have h₃ := model_dist hL na (by unfold n;omega) ht
    rw [←dist_eq_norm] at h₂ h₃ he ⊢
    apply (dist_triangle _ _ _).trans
    apply (add_le_add h₂ ((dist_triangle _ _ _).trans (add_le_add he h₃))).trans
    unfold A
    linarith only [ht',mul_le_mul_of_nonneg_left
      (log_le_log (Nat.cast_pos.mpr hL) (Nat.cast_le.mpr na))
      (mul_nonneg hη.le (sq_nonneg t))]
  have hh' : ‖odd M R t-model (log n) t‖ ≤ A/2+η/8 := by
    have h₂ := model_dist hm nb (by unfold n;omega) ht
    rw [←dist_eq_norm] at h₂ ho ⊢
    apply (dist_triangle _ _ _).trans
    apply (add_le_add ho h₂).trans
    unfold A
    linarith only [ht',abs_nonneg t,mul_le_mul_of_nonneg_left
      (log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr nb))
      (mul_nonneg hη.le (sq_nonneg t))]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hc)
  apply (half hl hu hm R t _).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg L))
    (mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg M))).trans
  change _ ≤ (n:ℝ)*A
  rw [show (n:ℝ) = L+M by exact Nat.cast_add ..]
  linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg M),
    mul_le_mul_of_nonneg_right h₁ hη.le,mul_nonneg (Nat.cast_nonneg M) hη.le]

theorem local_score (hr : 1≤R) : Local (score R) := by
  intro η hη
  have hp : 0<122+2*V := by have := V_pos; positivity
  filter_upwards [local_odd hr (half_pos hη),tiny zero_lt_one,
    tiny (show 0<η/8/(122+2*V) by positivity)] with t ho ht ht' N hn
  have hc : (122+2*V)*|t| ≤ η/8 := by
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp ht'
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hh : N≤1
    · have hz : score R 0=0 := Nat.eq_zero_of_le_zero (by simpa using now R 0)
      have he : N=1 := by omega
      simpa [he,mean,hz,model,damp,phase] using hη.le
    let M := N/2
    let L := N-M
    have h₁ : L < N := by unfold L M; omega
    have h₂ : N=L+M := by unfold L M; omega
    rw [h₂]
    exact cover (by unfold L M; omega) (by unfold L M; omega)
      (by unfold M; omega) ht hη hc (ih L h₁ (by unfold L M;omega)) (ho M (by unfold M;omega))

theorem local_of_le (hr : 1≤R) {f : ℕ → ℕ} (hf : ∀ n, f n ≤ score R n)
    {C : ℝ} (hc : 0<C)
    (h : ∀ N : ℕ, |(∑ i ∈ range N, (f i:ℝ))-N*(rate*log N)| ≤ N*C) : Local f := by
  obtain ⟨K,hk,hK⟩ := Plan.all _ hr
  intro η hη
  filter_upwards [local_score hr _ (half_pos hη),tiny
    (show 0<η/(4*(C+K)) by positivity)] with t h₁ ht N hn
  have hs : (∑ i ∈ range N, |(score R i:ℝ)-f i|) ≤ N*(C+K) := by
    simp_rw [fun i => abs_of_nonneg (sub_nonneg.mpr
      (Nat.cast_le (α:=ℝ) |>.mpr (hf i)))]
    rw [sum_sub_distrib]
    change total N R-_ ≤ _
    linarith only [(abs_le.mp (hK N)).2,(abs_le.mp (h N)).1]
  have h₂ := perturb _ _ hn hs t
  have h₃ := h₁ N hn
  rw [norm_sub_rev] at h₂
  rw [←dist_eq_norm] at h₂ h₃ ⊢
  apply (dist_triangle _ _ _).trans
  apply (add_le_add h₂ h₃).trans
  linarith only [(le_div_iff₀ (by positivity : 0<4*(C+K))).mp ht,
    mul_nonneg hη.le (mul_nonneg (sq_nonneg t) (Density.log_nat_nonneg N))]

#print axioms local_score
end Bounds.Normal
