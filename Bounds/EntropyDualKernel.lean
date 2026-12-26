import Bounds.EntropySpace
import Bounds.LadderSpreadWalk

/-! A finite duality argument. If a rational vector annihilates the
short integer relations of `W`, then a multiple of `W` approximates it
simultaneously modulo one. The proof averages squared Fourier kernels
over a finite cyclic group and uses exact orthogonality. -/

noncomputable section
namespace Bounds.Entropy.Dual
open Finset Bounds.Spread
open scoped Classical

variable {ι : Type} [Fintype ι] {D K M E H : ℕ}

private lemma wave_cancel {m : ℤ} (hm : m.natAbs < M) (hne : m ≠ 0) :
    wave M ((m:ℚ)/M) = 0 := by
  have hp : 0 < M := by omega
  have hn : phase ((m:ℚ)/M) ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    have hn' : (m:ℂ)/M = n := by
      apply mul_left_cancel₀ (show 2 * (Real.pi:ℂ) * Complex.I ≠ 0 by
        exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
          Complex.I_ne_zero)
      push_cast at hn
      linear_combination hn
    have hmn : m = n * M := by
      exact_mod_cast (div_eq_iff (by exact_mod_cast hp.ne' : (M:ℂ) ≠ 0)).mp hn'
    have hn0 : n ≠ 0 := fun he => hne (by rw [hmn, he, zero_mul])
    rw [hmn, Int.natAbs_mul, Int.natAbs_natCast] at hm
    exact hm.not_ge (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hn0))
  apply mul_left_cancel₀ (show phase ((m:ℚ)/M) - 1 ≠ 0 from sub_ne_zero.mpr hn)
  rw [mul_zero, mul_comm]
  unfold wave
  simp only [phase_nat_mul, geom_sum_mul]
  rw [← phase_nat_mul]
  rw [mul_div_cancel₀ _ (by positivity : (M:ℚ) ≠ 0), phase_int, sub_self]

private lemma phase_total (f : ι → ℚ) :
    phase (∑ i, f i) = ∏ i, phase (f i) := by
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, phase_add, ih]

private abbrev Vector (ι : Type) (D K : ℕ) := Fin K → ι → Fin D

private def coefficient (u : Vector ι D K) (i : ι) : ℤ := ∑ j, ((u j i).val:ℤ)

omit [Fintype ι] in
private lemma coefficient_bound (u v : Vector ι D K) (i : ι) :
    (coefficient u i - coefficient v i).natAbs ≤ K*D := by
  have hb (b : Vector ι D K) : 0 ≤ coefficient b i ∧ coefficient b i ≤ K*(D:ℤ) := by
    refine ⟨sum_nonneg (fun _ _ => by positivity), ?_⟩
    have h (j : Fin K) : ((b j i).val:ℤ) ≤ D := by exact_mod_cast (b j i).isLt.le
    simpa [coefficient] using sum_le_sum (s:=univ) (fun j _ => h j)
  have h₁ := hb u
  have h₂ := hb v
  omega

private def pairing (a : ι → ℤ) (x : ι → ℚ) : ℚ := ∑ i, (a i:ℚ) * x i

private def kernel (D K : ℕ) (x : ι → ℚ) : ℂ := (∏ i, wave D (x i)) ^ K

private lemma kernel_expansion (D K : ℕ) (x : ι → ℚ) :
    kernel D K x = ∑ u : Vector ι D K, phase (pairing (coefficient u) x) := by
  have h (u : Vector ι D K) :
      phase (pairing (coefficient u) x) = ∏ j, ∏ i, phase ((u j i).val * x i) := by
    unfold pairing coefficient
    push_cast
    simp only [sum_mul]
    rw [sum_comm]
    simp only [phase_total]
  have hs (i : ι) : wave D (x i) = ∑ d : Fin D, phase (d.val * x i) :=
    (Fin.sum_univ_eq_sum_range (fun j => phase (j * x i)) D).symm
  unfold kernel
  simp_rw [h, hs]
  rw [Fintype.prod_sum]
  rw [show ∀ z : ℂ, z^K = ∏ _ : Fin K, z by intro z; simp]
  rw [Fintype.prod_sum]

private lemma kernel_square (D K : ℕ) (x : ι → ℚ) :
    ((‖kernel D K x‖^2 : ℝ) : ℂ) =
      ∑ u : Vector ι D K, ∑ v : Vector ι D K,
        phase (pairing (fun i => coefficient u i - coefficient v i) x) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, kernel_expansion, map_sum, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [phase_conj, ← phase_add, ← sub_eq_add_neg]
  unfold pairing
  simp only [Int.cast_sub, sub_mul, sum_sub_distrib]

private def point (W : ι → ℤ) (y : ι → ℚ) (M t : ℕ) (i : ι) : ℚ :=
  (t:ℚ) / M * W i - y i

private def energy (D K M : ℕ) (W : ι → ℤ) (y : ι → ℚ) : ℝ :=
  ∑ t ∈ range M, ‖kernel D K (point W y M t)‖^2

private lemma total_phase (W a : ι → ℤ) (y : ι → ℚ) (M : ℕ) :
    (∑ t ∈ range M, phase (pairing a (point W y M t))) =
      wave M (((∑ i, a i * W i : ℤ) : ℚ) / M) * phase (-pairing a y) := by
  unfold wave
  rw [sum_mul]
  apply sum_congr rfl
  intro t _
  rw [← phase_add]
  congr 1
  unfold pairing point
  push_cast
  rw [← sub_eq_add_neg, div_eq_mul_inv (∑ i, _ * (W i:ℚ)), sum_mul, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

private lemma energy_shift {W : ι → ℤ} {y : ι → ℚ}
    (hM : Fintype.card ι * (K*D*H) < M) (hw : ∀ i, (W i).natAbs ≤ H)
    (hy : ∀ a : ι → ℤ, (∀ i, (a i).natAbs ≤ K*D) → (∑ i, a i * W i) = 0 →
      (∑ i, (a i:ℚ) * y i) = 0) :
    energy D K M W y = energy D K M W 0 := by
  have hc (u v : Vector ι D K) :
      let a := fun i => coefficient u i - coefficient v i
      (∑ t ∈ range M, phase (pairing a (point W y M t))) =
        ∑ t ∈ range M, phase (pairing a (point W 0 M t)) := by
    intro a
    rw [total_phase, total_phase]
    by_cases hz : (∑ i, a i * W i) = 0
    · have h : pairing a y = 0 := hy a (coefficient_bound u v) hz
      simp [h, show pairing a 0 = 0 by simp [pairing]]
    have hb : (∑ i, a i * W i).natAbs ≤ Fintype.card ι * (K*D*H) := by
      have hs : |∑ i, a i * W i| ≤ ∑ _ : ι, (↑(K*D*H) : ℤ) := by
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro i _
        rw [← Int.natCast_natAbs, Int.natAbs_mul]
        exact_mod_cast Nat.mul_le_mul (coefficient_bound u v i) (hw i)
      rw [sum_const, nsmul_eq_mul, card_univ, ← Int.natCast_natAbs] at hs
      exact_mod_cast hs
    rw [wave_cancel (hb.trans_lt hM) hz, zero_mul, zero_mul]
  apply Complex.ofReal_injective
  unfold energy
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  simp_rw [kernel_square]
  rw [sum_comm, sum_comm (s := range M)]
  apply sum_congr rfl
  intro u _
  rw [sum_comm, sum_comm (s := range M)]
  exact sum_congr rfl fun v _ => hc u v

private lemma kernel_zero (W : ι → ℤ) (D K M : ℕ) (hM : 0 < M) :
    (((D:ℝ) ^ Fintype.card ι)^K)^2 ≤ energy D K M W 0 := by
  have h := single_le_sum (s := range M)
    (f := fun t => ‖kernel D K (point W 0 M t)‖^2)
    (fun _ _ => sq_nonneg _) (mem_range.mpr hM)
  simpa [energy, kernel, point, wave, nsmul_eq_mul, norm_pow] using h

private lemma kernel_away {x : ι → ℚ}
    (h : ∃ i, ∀ z : ℤ, 1 ≤ (D:ℚ) * |x i - z|) (K : ℕ) :
    (2:ℝ)^K * ‖kernel D K x‖ ≤ ((D:ℝ) ^ Fintype.card ι)^K := by
  obtain ⟨i, hi⟩ := h
  have he : 2 * ‖∏ j, wave D (x j)‖ ≤ (D:ℝ) ^ Fintype.card ι := by
    rw [norm_prod]
    calc
      _ = ∏ j, (if j=i then (2:ℝ) else 1) * ‖wave D (x j)‖ := by
        rw [prod_mul_distrib, prod_ite_eq' _ i (fun _ => (2:ℝ)), if_pos (mem_univ _)]
      _ ≤ ∏ _j : ι, (D:ℝ) := by
        apply prod_le_prod (fun _ _ => by split <;> positivity)
        intro j _
        by_cases hj : j = i
        · subst j
          simpa using wave_close hi D
        · simpa [hj] using wave_norm D (x j)
      _ = _ := by simp
  rw [kernel, norm_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) he K

/-- Quantitative simultaneous approximation on the solution space. -/
theorem approximate {W : ι → ℤ} {y : ι → ℚ} (hD : 0 < D)
    (hM : Fintype.card ι * (K*D*H) < M) (hK : M < (2^K)^2)
    (hw : ∀ i, (W i).natAbs ≤ H)
    (hy : ∀ a : ι → ℤ, (∀ i, (a i).natAbs ≤ K*D) → (∑ i, a i * W i) = 0 →
      (∑ i, (a i:ℚ) * y i) = 0) :
    ∃ t < M, ∀ i, ∃ z : ℤ, (D:ℚ) * |(t:ℚ) / M * W i - y i - z| < 1 := by
  by_contra! hn
  let A := (((D:ℝ)^Fintype.card ι)^K)^2
  have hp : 0 < A := by unfold A; positivity
  have hhi : ((2:ℝ)^K)^2 * energy D K M W y ≤ (M:ℝ) * A := by
    unfold energy
    rw [mul_sum]
    have he (t : ℕ) (ht : t ∈ range M) :
        ((2:ℝ)^K)^2 * ‖kernel D K (point W y M t)‖^2 ≤ A := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (kernel_away (hn t (mem_range.mp ht)) K) 2
    simpa [nsmul_eq_mul] using sum_le_sum (s:=range M) he
  rw [energy_shift hM hw hy] at hhi
  have hlo : A ≤ energy D K M W 0 := kernel_zero W D K M (by omega)
  have h := (mul_le_mul_of_nonneg_left hlo (by positivity : (0:ℝ) ≤ (2^K)^2)).trans hhi
  exact (show (M:ℝ) < (2^K)^2 by exact_mod_cast hK).not_ge
    (le_of_mul_le_mul_right h hp)

end Bounds.Entropy.Dual
