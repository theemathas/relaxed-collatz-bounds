import Bounds.RidoutBoxBasic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Exponential upper estimate from prescribed Taylor vanishings.
All constants are uniform in the weights, the coefficient vector,
and the order of the chosen Euler derivatives. -/

noncomputable section
namespace Bounds.Ridout
open Real Finset

variable {n : ℕ} {d j N : Fin n → ℕ} {C : ℕ} {L ε : ℝ}
    {g : Fin n → ℝ} {x : Fin n → ℚ} {c : Box d → ℤ}

private def moment (c : Box d → ℤ) (j : Fin n → ℕ) (h : Box d) : ℤ :=
  ∑ v, c v * ∏ i, (((v i).val:ℤ)^j i * (Nat.choose (v i).val (h i).val:ℤ))

private lemma expand_one (x : ℝ) (v d j : ℕ) (hv : v ≤ d) :
    (v:ℝ)^j * x^v = ∑ h : Fin (d+1),
      ((v:ℝ)^j * (Nat.choose v h.val:ℝ)) * (x-1)^h.val := by
  have h : x^v = ∑ i ∈ range (v+1), (x-1)^i * (Nat.choose v i:ℝ) := by
    simpa using add_pow (x-1) 1 v
  rw [h,mul_sum]
  rw [Fin.sum_univ_eq_sum_range
    (fun i => ((v:ℝ)^j * (Nat.choose v i:ℝ)) * (x-1)^i)]
  rw [← sum_subset (range_mono (Nat.succ_le_succ hv))
    (f := fun i => ((v:ℝ)^j * (Nat.choose v i:ℝ)) * (x-1)^i) (by
      intro i _ hi
      simp [Nat.choose_eq_zero_of_lt (show v < i from not_lt.mp (mt mem_range.mpr hi))])]
  exact sum_congr rfl fun _ _ => by ring

private lemma expand_box (x : Fin n → ℚ) (c : Box d → ℤ) (j : Fin n → ℕ) :
    ((∑ v, (c v:ℚ) * ∏ i, (((v i).val:ℚ)^(j i) * x i^(v i).val) : ℚ):ℝ) =
      ∑ h : Box d, (moment c j h:ℝ) * ∏ i, ((x i:ℝ)-1)^(h i).val := by
  push_cast
  simp only [moment,Int.cast_sum,Int.cast_mul,Int.cast_prod,Int.cast_pow,Int.cast_natCast]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (γ := Box d)]
  apply sum_congr rfl
  intro v _
  have he (i : Fin n) := expand_one (x i) (v i).val (d i) (j i) (Nat.le_of_lt_succ (v i).isLt)
  rw [prod_congr rfl (fun i _ => he i), Fintype.prod_sum, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by rw [Finset.prod_mul_distrib, mul_assoc]

def amplitude (d N : Fin n → ℕ) : ℝ :=
  ∏ i, ((d i:ℝ)+1)^(N i) * 2^(d i)

private lemma amp_pos (d N : Fin n → ℕ) : 0 < amplitude d N :=
  prod_pos fun _ _ => by positivity

private lemma bound_moment (hc : ∀ v, (c v).natAbs ≤ C) (hj : ∀ i, j i ≤ N i)
    (h : Box d) : |(moment c j h:ℝ)| ≤
      Fintype.card (Box d) * ((C:ℝ)*amplitude d N) := by
  unfold moment
  push_cast
  apply (abs_sum_le_sum_abs ..).trans
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro v _
  rw [abs_mul,abs_prod,← Int.cast_abs,← Nat.cast_natAbs]
  apply mul_le_mul (by exact_mod_cast hc v) _ (by positivity) (by positivity)
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro i _
  have hi := Nat.le_of_lt_succ (v i).isLt
  rw [abs_of_nonneg (by positivity : 0 ≤ ((v i).val:ℝ)^(j i) * (Nat.choose _ _:ℝ))]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (show ((v i).val:ℝ) ≤ (d i:ℝ)+1 by
      exact_mod_cast (show (v i).val ≤ d i+1 by omega)) _).trans
    exact pow_le_pow_right₀ (by simp) (hj i)
  · exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hi)

private lemma decay {η : ℝ} (hd : ∀ i, 0 < d i)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (hL : 0 < L)
    (hx : ∀ i, |(x i:ℝ)-1| ≤ exp (-(L*g i/d i)))
    (hj : ∀ i, (j i:ℝ) ≤ η*d i) (h : Box d)
    (hh : (∑ i, g i)/2-ε*n < ∑ i, ((j i:ℝ)+(h i).val)/d i*g i) :
    |∏ i, ((x i:ℝ)-1)^(h i).val| ≤ exp (L*((ε+η)*n - (∑ i, g i)/2)) := by
  have hj' : (∑ i, (j i:ℝ)/d i*g i) ≤ n * η := by
    calc
      _ ≤ ∑ _ : Fin n, η := by
        apply sum_le_sum
        intro i _
        apply (mul_le_of_le_one_right (by positivity) (hg i).2).trans
        exact (div_le_iff₀ (by exact_mod_cast hd i : (0:ℝ) < d i)).mpr (hj i)
      _ = _ := by simp
  simp_rw [add_div, add_mul] at hh
  rw [sum_add_distrib] at hh
  rw [abs_prod]
  calc
    _ ≤ ∏ i, exp (-(L*g i/d i))^(h i).val := by
      apply prod_le_prod (fun _ _ => abs_nonneg _)
      intro i _
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
    _ = exp (L * (-(∑ i, ((h i).val:ℝ)/d i*g i))) := by
      rw [← sum_neg_distrib,Finset.mul_sum,Real.exp_sum]
      apply prod_congr rfl
      intro i _
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left (by linarith only [hh,hj']) hL.le

theorem upper_explicit {n : ℕ} {d : Fin n → ℕ} {ε η : ℝ} (hd : ∀ i, 0 < d i) (C : ℕ) (N : Fin n → ℕ) :
    ∀ (g : Fin n → ℝ) (L : ℝ) (x : Fin n → ℚ)
      (c : Box d → ℤ) (j : Fin n → ℕ),
      (∀ i, g i ∈ Set.Icc 0 1) → 0 < L → (∀ i, |(x i:ℝ)-1| ≤ exp (-(L*g i/d i))) →
      (∀ v, (c v).natAbs ≤ C) → (∀ i, (j i:ℝ) ≤ η*d i) →
      (∀ i, j i ≤ N i) →
      (∀ h : Fin n → ℕ, (∑ i, ((j i:ℝ)+h i)/d i*g i) ≤ (∑ i, g i)/2-ε*n →
        ∑ v, c v * ∏ i, (((v i).val:ℤ)^j i * (Nat.choose (v i).val (h i):ℤ)) = 0) →
      |((∑ v, (c v:ℚ) * ∏ i, (((v i).val:ℚ)^(j i) * x i^(v i).val) : ℚ):ℝ)| ≤
        (Fintype.card (Box d) * ((Fintype.card (Box d):ℝ) * ((C:ℝ)*amplitude d N))) *
          exp (L*((ε+η)*n - (∑ i, g i)/2)) := by
  let A : ℝ := Fintype.card (Box d) * ((C:ℝ) * amplitude d N)
  have hp := amp_pos d N
  intro g L x c j hg hL hx hc hj hj' hz
  let E := exp (L*((ε+η)*n - (∑ i, g i)/2))
  rw [expand_box]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ : Box d, A*E := by
      apply sum_le_sum
      intro h _
      rw [abs_mul]
      by_cases ht : (∑ i, ((j i:ℝ)+(h i).val)/d i*g i) ≤ (∑ i, g i)/2-ε*n
      · have hm : moment c j h = 0 := hz (fun i => (h i).val) ht
        rw [hm, Int.cast_zero, abs_zero, zero_mul]
        unfold A E
        positivity
      · exact mul_le_mul (bound_moment hc hj' h) (decay hd hg hL hx hj h (lt_of_not_ge ht))
          (abs_nonneg _) (by unfold A; positivity)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]

theorem upper {n : ℕ} {d : Fin n → ℕ} {ε : ℝ} (hd : ∀ i, 0 < d i) (he : 0 < ε) (C : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (g : Fin n → ℝ) (L : ℝ) (x : Fin n → ℚ)
      (c : Box d → ℤ) (j : Fin n → ℕ),
      (∀ i, g i ∈ Set.Icc 0 1) → 0 < L → (∀ i, |(x i:ℝ)-1| ≤ exp (-(L*g i/d i))) →
      (∀ v, (c v).natAbs ≤ C) → (∀ i, (j i:ℝ) ≤ ε*d i) →
      (∀ h : Fin n → ℕ, (∑ i, ((j i:ℝ)+h i)/d i*g i) ≤ (∑ i, g i)/2-ε*n →
        ∑ v, c v * ∏ i, (((v i).val:ℤ)^j i * (Nat.choose (v i).val (h i):ℤ)) = 0) →
      |((∑ v, (c v:ℚ) * ∏ i, (((v i).val:ℚ)^(j i) * x i^(v i).val) : ℚ):ℝ)| ≤
        K * exp (L*(2*ε*n - (∑ i, g i)/2)) := by
  choose N hN using fun i => exists_nat_ge (ε * d i)
  let A : ℝ := Fintype.card (Box d) * ((C:ℝ) * amplitude d N)
  have hp := amp_pos d N
  refine ⟨Fintype.card (Box d) * A + ε, by unfold A; positivity, ?_⟩
  intro g L x c j hg hL hx hc hj hz
  have hj' (i) : j i ≤ N i := by exact_mod_cast (hj i).trans (hN i)
  rw [two_mul ε]
  exact (upper_explicit (ε:=ε) hd C N g L x c j hg hL hx hc hj hj' hz).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he.le) (Real.exp_pos _).le)

end Bounds.Ridout
