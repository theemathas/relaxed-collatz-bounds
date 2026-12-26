import Bounds.LadderSpreadWalk

/-!
# A covering criterion from a finite Fourier estimate

Sum a squared geometric sum over the walks. The constant Fourier
coefficient comes from the diagonal. Every other coefficient is
small by the phase cancellation hypothesis.
-/

namespace Bounds.Spread
open Finset

private theorem phase_square (M : ℕ) (x : ℚ) :
    wave M x * (starRingEnd ℂ) (wave M x) =
      ∑ j ∈ range M, ∑ k ∈ range M, phase (((j:ℚ)-k)*x) := by
  unfold wave
  rw [map_sum, sum_mul]
  refine sum_congr rfl (fun j _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun k _ => ?_)
  rw [phase_conj, ← phase_add,sub_mul,sub_eq_add_neg]

private theorem off_diagonal {N D K M : ℕ} {r : ℚ}
    (hgap : ∀ t : ℕ, 1 ≤ t → t ≤ M →
      ∃ i : Fin N, ∀ z : ℤ, 1 ≤ (D:ℚ) * |t*r^i.val-z|)
    (y : ℚ) {j k : ℕ} (hj : j < M) (hk : k < M) (hne : j ≠ k) :
    (2:ℝ)^K * ‖∑ u : Walk N D K, phase (((j:ℚ)-k) * (linear r (counts u)-y))‖ ≤
      Fintype.card (Walk N D K) := by
  rcases lt_or_gt_of_ne hne with h|h
  · have h₀ := hgap (k-j) (by omega) (by omega)
    have h₁ := walk_shift (K:=K) y h₀
    rw [← Complex.norm_conj, map_sum]
    simp_rw [phase_conj,← neg_mul,neg_sub]
    rw [Nat.cast_sub h.le] at h₁
    exact h₁
  · have h₀ := hgap (j-k) (by omega) (by omega)
    have h₁ := walk_shift (K:=K) y h₀
    rwa [Nat.cast_sub h.le] at h₁

private theorem kernel_bound {ι : Type} [Fintype ι] {M K : ℕ}
    (x : ι → ℚ)
    (hc : ∀ j < M, ∀ k < M, j ≠ k →
      (2:ℝ)^K * ‖∑ u, phase (((j:ℚ)-k) * x u)‖ ≤ Fintype.card ι) :
    (2:ℝ)^K * ‖(M:ℂ)*Fintype.card ι -
      ∑ u, wave M (x u) * (starRingEnd ℂ) (wave M (x u))‖ ≤
      M*(M*(Fintype.card ι:ℝ)) := by
  let S := fun j k : ℕ => ∑ u, phase (((j:ℚ)-k) * x u)
  have he : (∑ u, wave M (x u) * (starRingEnd ℂ) (wave M (x u))) =
      ∑ j ∈ range M, ∑ k ∈ range M, S j k := by
    simp_rw [phase_square]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  have hdiag : (M:ℂ)*Fintype.card ι =
      ∑ j ∈ range M, ∑ k ∈ range M, if j=k then (Fintype.card ι:ℂ) else 0 := by
    simp only [sum_ite_eq]
    calc
      _ = ∑ _j ∈ range M, (Fintype.card ι:ℂ) := by simp [nsmul_eq_mul]
      _ = _ := sum_congr rfl (fun j hj => (if_pos hj).symm)
  let F := fun j k : ℕ => (if j=k then (Fintype.card ι:ℂ) else 0) - S j k
  have hF (j : ℕ) (hj : j ∈ range M) (k : ℕ) (hk : k ∈ range M) :
      (2:ℝ)^K * ‖F j k‖ ≤ Fintype.card ι := by
    by_cases h : j=k
    · subst k
      simp [F,S]
    · simpa [F,h,S] using hc j (mem_range.mp hj) k (mem_range.mp hk) h
  have h₁ (j : ℕ) (hj : j ∈ range M) :
      (2:ℝ)^K * ‖∑ k ∈ range M, F j k‖ ≤ M*(Fintype.card ι:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [mul_sum]
    simpa [nsmul_eq_mul] using sum_le_sum (s:=range M) (fun k hk => hF j hj k hk)
  rw [he,hdiag,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [mul_sum]
  simpa [F,nsmul_eq_mul] using sum_le_sum (s:=range M) (fun j hj => h₁ j hj)

private theorem kernel_cover {ι : Type} [Fintype ι] {M K Q : ℕ}
    (x : ι → ℚ) (hcard : 0 < Fintype.card ι) (hQ : 0 < Q)
    (hM : M=Q^2) (hK : 2^K=2*M)
    (hc : ∀ j < M, ∀ k < M, j ≠ k →
      (2:ℝ)^K * ‖∑ u, phase (((j:ℚ)-k) * x u)‖ ≤ Fintype.card ι) :
    ∃ u, ∃ z : ℤ, (Q:ℚ)*|x u-z| < 1 := by
  by_contra! h
  let F (u : ι) := wave M (x u) * (starRingEnd ℂ) (wave M (x u))
  have hM' : (M:ℝ) = Q^2 := by exact_mod_cast hM
  have hK' : (2:ℝ)^K = 2*M := by exact_mod_cast hK
  have hm : 0 < (M:ℝ) := by rw [hM']; positivity
  have hu (u : ι) : 4*‖F u‖ ≤ M := by
    have hw := wave_close (h u) M
    unfold F
    rw [norm_mul,Complex.norm_conj,hM']
    nlinarith [norm_nonneg (wave M (x u))]
  have hsum : 4*‖∑ u, F u‖ ≤ (Fintype.card ι:ℝ)*M := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)).trans ?_
    rw [mul_sum]
    simpa [nsmul_eq_mul] using sum_le_sum (s:=univ) (fun u _ => hu u)
  have he := kernel_bound (K:=K) x hc
  rw [hK',mul_comm 2,mul_assoc] at he
  have he' : 2*‖(M:ℂ)*Fintype.card ι - ∑ u, F u‖ ≤ M*(Fintype.card ι:ℝ) :=
    le_of_mul_le_mul_left he hm
  have ht := norm_sub_le ((M:ℂ)*Fintype.card ι - ∑ u, F u) (-(∑ u, F u))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_mul,Complex.norm_natCast,
    Complex.norm_natCast] at ht
  linarith [show (0:ℝ)<M*Fintype.card ι by positivity]

theorem walk_cover {N D K M Q : ℕ} {r : ℚ}
    (hD : 0 < D) (hQ : 0 < Q) (hM : M=Q^2) (hK : 2^K=2*M)
    (hgap : ∀ t : ℕ, 1 ≤ t → t ≤ M →
      ∃ i : Fin N, ∀ z : ℤ, 1 ≤ (D:ℚ) * |t*r^i.val-z|)
    (y : ℚ) :
    ∃ a : Fin N → ℤ, (∀ i, (a i).natAbs ≤ K*D) ∧
      ∃ z : ℤ, (Q:ℚ)*|linear r a-y-z| < 1 := by
  have hcard : 0 < Fintype.card (Walk N D K) := by
    simp only [Walk,Fintype.card_fun,Fintype.card_fin]
    positivity
  obtain ⟨u,z,hz⟩ := kernel_cover (fun u : Walk N D K => linear r (counts u)-y)
    hcard hQ hM hK (fun _ hj _ hk hne => off_diagonal hgap y hj hk hne)
  exact ⟨counts u,counts_bound u,z,hz⟩

end Bounds.Spread
