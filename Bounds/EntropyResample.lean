import Bounds.EntropyResampleScale

/-! Iteration of a one-block comparison. A telescoping estimate limits the
sum of the errors before we reach a scale where every input hits. -/

noncomputable section
namespace Bounds.Resample
open Real Filter
open scoped Classical

theorem fail_le (C : ℝ) (z N : ℕ) : fail C z N ≤ 1 := by
  unfold fail
  rcases Nat.eq_zero_or_pos N with hn | hn
  · simp [hn]
  exact div_le_one_of_le₀ (Density.mass_le N _) (by positivity)

private theorem ordinary_size (x t : ℕ) :
    Prefix.ordinary^[t] x ≤ 4^t * x := by
  have hb : ∀ y : ℕ, Prefix.ordinary y ≤ 4*y := by
    intro y
    unfold Prefix.ordinary
    split <;> omega
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (hb _).trans (Nat.mul_le_mul_left _ ih)

private theorem hit_large {C : ℝ} (hc : Density.benchmark < C)
    {z N x : ℕ} (hx : x < N) (hz : 3 * Nat.log 2 N + 2 ≤ z) :
    hit C N z x := by
  let t := Nat.log 2 N
  have hn : 0 < N := by omega
  have hu : N < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide) N
  refine ⟨t, ?_, ?_, ?_⟩
  · by_cases hn' : N = 1
    · simp [hn']
    have ht : 1 ≤ t := Nat.log_pos (by decide) (by omega)
    have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
    have h := log_le_log (show 0 < (N:ℝ) by positivity)
      (show (N:ℝ) ≤ 2^(t+1) by exact_mod_cast hu.le)
    rw [log_pow] at h
    push_cast at h
    have l : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [h,ht',l,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) t)]
  · have h := log_le_log (by positivity : (0:ℝ)<2^t)
      (show (2:ℝ)^t ≤ N by exact_mod_cast Nat.pow_log_le_self 2 hn.ne')
    rw [log_pow] at h
    linarith only [mul_le_mul_of_nonneg_left h (Density.benchmark_pos.trans hc).le,
      mul_le_mul_of_nonneg_left (benchmark_time hc) (Nat.cast_nonneg (α := ℝ) t)]
  · have h : 2*x+1 ≤ 2^(t+2) := by rw [show t+2=t+1+1 by omega,pow_succ]; omega
    refine (ordinary_size _ _).trans ((Nat.mul_le_mul_left _ h).trans ?_)
    rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold t; omega)

/-- Failure is impossible when the target bit size is too large. -/
theorem fail_size {C : ℝ} (hc : Density.benchmark < C)
    {z N : ℕ} (hf : 0 < fail C z N) : (z:ℝ) + 1 ≤ 4000 * (scale N + 1 : ℝ) := by
  have hz : z < 3 * Nat.log 2 N + 2 := by
    by_contra! h
    unfold fail at hf
    rw [Density.mass_zero (fun x hx hp => hp (hit_large hc hx h)), zero_div] at hf
    exact lt_irrefl _ hf
  exact_mod_cast (show z + 1 ≤ 4000 * (scale N + 1) by unfold scale; omega)

private theorem telescope {d K : ℝ} (hd : 1 ≤ d) (hk : 0 < K) (a : ℕ) :
    K / d^(a+1+1) + (2*K) / (d+1)^(a+1) ≤ (2*K) / d^(a+1) := by
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hl : d^a * (d+1) ≤ (d+1)^(a+1) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hd0.le (by linarith) _) (by positivity)
  refine (add_le_add_right (div_le_div_of_nonneg_left (by positivity)
    (by positivity) hl) _).trans ?_
  rw [pow_succ d (a+1),pow_succ d a]
  field_simp
  nlinarith

private theorem terminal {D J z d : ℝ} {A : ℕ} (hd : 1 ≤ d) (hz : 0 ≤ z)
    (hj : 0 ≤ J) (h : z + 1 ≤ 4000 * (d+1)) (hu : D ≤ J / d^A) :
    D ≤ 8000^A * J / (z+1)^A := by
  have h₁ : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have h₂ : (z+1)^A ≤ 8000^A * d^A := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hd,h]) _
  refine hu.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
  rw [mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₂ hj

/-- Every fixed saving in the target bit length follows from the
one-block law at one higher exponent. The bound is uniform in N. -/
theorem iterate {C : ℝ} (hc : Density.benchmark < C) (h : StepLaw C) (A : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z N : ℕ), fail C z N ≤ K / (z+1:ℝ)^A := by
  rcases A with _ | a
  · exact ⟨1, zero_lt_one, fun z N => by simpa using fail_le C z N⟩
  obtain ⟨ε,hε,hm⟩ := eventual_move hc
  obtain ⟨K,hk,he⟩ := h (a+1+1) ε hε
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hm.and he)
  let U := (scale T:ℝ) + 1
  let J := U^(a+1) + 2*K
  have hU : 0 < U := by unfold U; positivity
  have hJ : 0 < J := by unfold J; positivity
  refine ⟨8000^(a+1) * J, by positivity, ?_⟩
  intro z N
  by_cases hf : 0 < fail C z N
  swap
  · exact (not_lt.mp hf).trans (by positivity)
  suffices hp : fail C z N + 2*K / (scale N + 1:ℝ)^(a+1) ≤
      8000^(a+1) * J / (z+1:ℝ)^(a+1) from
    (le_add_of_nonneg_right (by positivity)).trans hp
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hz := fail_size hc hf
    by_cases hn : T ≤ N
    · obtain ⟨⟨hd,hs⟩,hx⟩ := hT N hn
      obtain ⟨s,hg,hf'⟩ := hx z (fun s hs' => (hs s hs').1)
      let H := nextN N (scale N) s
      have hd' : (1:ℝ) ≤ scale N := by exact_mod_cast hd
      have h₁ : fail C z N + 2*K / (scale N + 1:ℝ)^(a+1) ≤
          fail C z H + 2*K / (scale N:ℝ)^(a+1) := by
        refine (add_le_add_left hf' _).trans ?_
        rw [add_assoc]
        exact add_le_add_right (telescope hd' hk a) _
      refine h₁.trans ?_
      by_cases hh : 0 < fail C z H
      · have hl : scale H < scale N := (hs s hg).2
        have hh' : H < N := by
          by_contra! h'
          exact (Nat.not_le_of_lt hl) (Nat.div_le_div_right (Nat.log_mono_right h'))
        refine le_trans ?_ (ih H hh' hh)
        exact add_le_add_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity)
            (show (scale H:ℝ)+1 ≤ scale N by exact_mod_cast hl) _)) _
      · refine terminal hd' (Nat.cast_nonneg _) hJ.le hz ?_
        refine (add_le_of_nonpos_left (not_lt.mp hh)).trans ?_
        exact div_le_div_of_nonneg_right
          (le_add_of_nonneg_left (show 0 ≤ U^(a+1) by positivity)) (by positivity)
    · have hs : scale N ≤ scale T :=
        Nat.div_le_div_right (Nat.log_mono_right (not_le.mp hn).le)
      have hu : ((scale N:ℝ)+1)^(a+1) ≤ U^(a+1) :=
        pow_le_pow_left₀ (by positivity) (add_le_add_left (Nat.cast_le.mpr hs) _) _
      refine terminal (show (1:ℝ) ≤ (scale N:ℝ)+1 by simp)
        (Nat.cast_nonneg _) hJ.le (by linarith only [hz]) ?_
      unfold J
      rw [add_div]
      refine add_le_add_left ((fail_le C z N).trans ?_) _
      exact (one_le_div (by positivity)).mpr hu

end Bounds.Resample
