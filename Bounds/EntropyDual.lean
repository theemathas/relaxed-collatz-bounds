import Bounds.EntropyDualKernel
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A rank comparison in the other direction. Near integer multiples
of the sample detect every nonzero vector in the solution space.
The precision loss is explicit. -/

noncomputable section
namespace Bounds.Entropy
open Finset Module
open scoped Classical

variable {U : Finset ℕ} {W : ℕ → ℤ} {D K M G H F : ℕ}

/-- Rational vectors obtained by rounding a common scalar multiple
of `W` exceptionally well. Outside `U` we extend by zero. -/
def Close (U : Finset ℕ) (W : ℕ → ℤ) (D : ℕ) (v : ℕ → ℚ) : Prop :=
  (∀ i, i ∉ U → v i = 0) ∧ (∀ i ∈ U, ∃ z : ℤ, v i = z) ∧
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧
      ∀ i ∈ U, D * |t * W i - v i| ≤ (U.card:ℚ) + 2

def closeSpace (U : Finset ℕ) (W : ℕ → ℤ) (D : ℕ) : Submodule ℚ (ℕ → ℚ) :=
  Submodule.span ℚ {v | Close U W D v}

private lemma approximate_S (hD : 0 < D)
    (hM : U.card * (K*D*H) < M) (hK : M < (2^K)^2)
    (hw : ∀ i ∈ U, (W i).natAbs ≤ H) (hG : K*D ≤ 2^G)
    {y : ℕ → ℚ} (hy : y ∈ S U W G) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧
      ∀ i ∈ U, ∃ z : ℤ, (D:ℚ) * |t * W i - y i - z| < 1 := by
  have hm : Fintype.card U * (K*D*H) < M := by simpa using hM
  have hl (a : U → ℤ) (ha : ∀ i, (a i).natAbs ≤ K*D)
      (he : (∑ i, a i * W i.val) = 0) : (∑ i, (a i:ℚ) * y i.val) = 0 := by
    let b (i : ℕ) := if h : i ∈ U then a ⟨i,h⟩ else 0
    have h' (i : U) : b i.val = a i := by simp [b, i.property]
    have hx : (∑ i ∈ U, b i * W i) = 0 := by
      rw [← sum_coe_sort]
      simpa only [h'] using he
    have hz := (mem_S.mp hy).2 b (by
      intro i hi
      exact (show (b i).natAbs ≤ K*D by simpa [b,hi] using ha ⟨i,hi⟩).trans hG) hx
    rw [← sum_coe_sort] at hz
    simpa only [h'] using hz
  obtain ⟨u, hu, ha⟩ := Dual.approximate hD hm hK
    (W := fun i => W i.val) (y := fun i => y i.val) (fun i => hw i.val i.property) hl
  have hmp : (0:ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  exact ⟨(u:ℚ)/M, by positivity, (div_le_one hmp).mpr (by exact_mod_cast hu.le),
    fun i hi => ha ⟨i,hi⟩⟩

private lemma close_approx (hD : 0 < D)
    (hM : U.card * (K*D*H) < M) (hK : M < (2^K)^2)
    (hw : ∀ i ∈ U, (W i).natAbs ≤ H) (hG : K*D ≤ 2^G)
    {x : ℕ → ℚ} (hx : x ∈ S U W G) (hx' : ∀ i ∈ U, |x i| ≤ (U.card:ℚ) + 1) :
    ∃ t : ℚ, ∃ v, Close U W D v ∧ ∀ i ∈ U, |x i - D * (t * W i - v i)| ≤ 1 := by
  have hy := (S U W G).smul_mem (D:ℚ)⁻¹ hx
  obtain ⟨t, ht, ht', h⟩ := approximate_S hD hM hK hw hG hy
  have hall (i : ℕ) : ∃ z : ℤ, i ∈ U →
      |x i - D * (t * W i - z)| ≤ 1 := by
    by_cases hi : i ∈ U
    · obtain ⟨z, hz⟩ := h i hi
      refine ⟨z, fun _ => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, ← abs_of_pos (by positivity : (0:ℚ) < D), ← abs_mul]
        at hz
      rw [abs_of_pos (by positivity : (0:ℚ) < D)] at hz
      rw [abs_sub_comm]
      convert hz.le using 2
      field_simp
      ring
    · exact ⟨0, fun h => (hi h).elim⟩
  choose z hz using hall
  let v (i : ℕ) : ℚ := if i ∈ U then z i else 0
  have hv (i : ℕ) (hi : i ∈ U) : |x i - D * (t * W i - v i)| ≤ 1 := by
    simpa [v, hi] using hz i hi
  refine ⟨t,v, ⟨fun i hi => if_neg hi, fun i hi => ⟨z i,if_pos hi⟩, t,ht,ht',?_⟩, hv⟩
  intro i hi
  have hd : |(D:ℚ)| = D := abs_of_nonneg (by positivity)
  rw [← hd, ← abs_mul]
  calc
    _ = |x i - (x i - D * (t * W i - v i))| := by rw [sub_sub_cancel]
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by linarith only [hx' i hi, hv i hi]


/-- The near integer vectors detect any nonzero vector of `S`. -/
theorem close_detect (hD : 0 < D)
    (hM : U.card * (K*D*H) < M) (hK : M < (2^K)^2)
    (hw : ∀ i ∈ U, (W i).natAbs ≤ H) (hG : K*D ≤ 2^G)
    {x : ℕ → ℚ} (hx : x ∈ S U W G)
    (ho : ∀ v, Close U W D v → (∑ i ∈ U, x i * v i) = 0) :
    x = 0 := by
  by_contra hn
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have hi' : i ∈ U := by
    by_contra h
    exact hi ((mem_S.mp hx).1 i h)
  obtain ⟨p,hp,hmax⟩ := exists_max_image U (fun j => |x j|) ⟨i,hi'⟩
  have hx' := (abs_pos.mpr hi).trans_le (hmax _ hi')
  let C : ℚ := U.card + 1
  let r := C / |x p|
  let y := r • x
  have hc : 0 < C := by unfold C; positivity
  have hr : 0 < r := div_pos hc hx'
  have he (j : ℕ) : |y j| = r * |x j| := by
    simp [y, abs_mul, abs_of_pos hr]
  have hp' : |y p| = C := (he p).trans (div_mul_cancel₀ _ hx'.ne')
  have hm (j : ℕ) (hj : j ∈ U) : |y j| ≤ C := by
    rw [← hp', he, he]
    exact mul_le_mul_of_nonneg_left (hmax _ hj) hr.le
  have hy (v : ℕ → ℚ) (hv : Close U W D v) : (∑ i ∈ U, y i * v i) = 0 := by
    simp only [y, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, ho v hv, mul_zero]
  have hW : (∑ i ∈ U, y i * (W i:ℚ)) = 0 := by
    let w (i : ℕ) : ℚ := if i ∈ U then W i else 0
    have hc' : Close U W D w := by
      refine ⟨fun j hj => if_neg hj, fun j hj => ⟨W j, if_pos hj⟩, 1, by norm_num, le_rfl, ?_⟩
      intro j hj
      simp [w, hj]
      positivity
    exact (sum_congr rfl (g := fun j => y j * w j) fun j hj => by simp [w,hj]).trans (hy _ hc')
  obtain ⟨t,v,hv,ha⟩ := close_approx hD hM hK hw hG ((S U W G).smul_mem r hx) hm
  have hz : (∑ j ∈ U, y j * (D * (t * W j - v j))) = 0 := by
    calc
      _ = (D:ℚ) * (t * ∑ j ∈ U, y j * W j - ∑ j ∈ U, y j * v j) := by
        simp only [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hW, hy v hv]; ring
  have hle : C^2 ≤ U.card * C := by
    calc
      _ = y p * y p := by rw [← hp', sq_abs, sq]
      _ ≤ ∑ j ∈ U, y j * y j := single_le_sum (fun _ _ => mul_self_nonneg _) hp
      _ = ∑ j ∈ U, y j * (y j - D * (t * W j - v j)) := by
        simp only [mul_sub (y _) (y _), sum_sub_distrib, hz, sub_zero]
      _ ≤ ∑ _j ∈ U, C := by
        apply sum_le_sum
        intro j hj
        apply (le_abs_self _).trans
        rw [abs_mul]
        have h : |y j - D * (t * W j - v j)| ≤ 1 := ha j hj
        exact (mul_le_of_le_one_right (abs_nonneg _) h).trans (hm j hj)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [sq] at hle
  have := le_of_mul_le_mul_right hle hc
  unfold C at this
  linarith

private def test (U : Finset ℕ) (A V : Submodule ℚ (ℕ → ℚ)) : A →ₗ[ℚ] Module.Dual ℚ V where
  toFun x :=
    { toFun := fun v => ∑ i ∈ U, x.val i * v.val i
      map_add' := by intros; simp [mul_add, sum_add_distrib]
      map_smul' := by intros; simp [mul_left_comm, mul_sum] }
  map_add' := by
    intro x y
    ext v
    simp [add_mul, sum_add_distrib]
  map_smul' := by
    intro c x
    ext v
    simp [mul_assoc, mul_sum]

/-- Any finite-dimensional space containing all exceptionally good
integer roundings must have dimension at least that of `S`. -/
theorem rank_le_of_close (hD : 0 < D)
    (hM : U.card * (K*D*H) < M) (hK : M < (2^K)^2)
    (hw : ∀ i ∈ U, (W i).natAbs ≤ H) (hG : K*D ≤ 2^G)
    {V : Submodule ℚ (ℕ → ℚ)} [FiniteDimensional ℚ V]
    (hv : ∀ v, Close U W D v → v ∈ V) :
    finrank ℚ (S U W G) ≤ finrank ℚ V := by
  have hi : Function.Injective (test U (S U W G) V) := by
    intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply close_detect hD hM hK hw hG ((S U W G).sub_mem x.property y.property)
    intro v h
    simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr (LinearMap.congr_fun he ⟨v,hv v h⟩)
  exact (LinearMap.finrank_le_finrank_of_injective hi).trans_eq Subspace.dual_finrank_eq

/-- Converse inclusion after reducing the short-relation threshold.
The integral pairing has magnitude less than one. -/
theorem closeSpace_le (hD : U.card * 2^F * (U.card + 2) < D) :
    closeSpace U W D ≤ S U W F := by
  apply Submodule.span_le.mpr
  intro v hv
  obtain ⟨hv₀, hv₁, t, _, _, hv₂⟩ := show Close U W D v from hv
  refine mem_S.mpr ⟨hv₀, ?_⟩
  intro a ha he
  have hint : ∃ z : ℤ, (∑ i ∈ U, (a i:ℚ) * v i) = z := by
    have hx (i : ℕ) : ∃ z : ℤ, i ∈ U → v i = z := by
      by_cases hi : i ∈ U
      · obtain ⟨z,hz⟩ := hv₁ i hi
        exact ⟨z,fun _ => hz⟩
      · exact ⟨0,fun h => (hi h).elim⟩
    choose z hz using hx
    refine ⟨∑ i ∈ U, a i * z i, ?_⟩
    push_cast
    exact sum_congr rfl fun i hi => by rw [hz i hi]
  obtain ⟨z,hz⟩ := hint
  have hb : (D:ℚ) * |(z:ℚ)| < D := by
    calc
      _ = |∑ i ∈ U, (a i:ℚ) * (D * (t * W i - v i))| := by
        have he' : (∑ i ∈ U, (a i:ℚ) * W i) = 0 := by exact_mod_cast he
        have hid : (∑ i ∈ U, (a i:ℚ) * (D * (t * W i - v i))) =
            D * (t * (∑ i ∈ U, (a i:ℚ) * W i) - ∑ i ∈ U, (a i:ℚ) * v i) := by
          simp only [mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun _ _ => by ring
        rw [hid, he', mul_zero, zero_sub, hz, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ (D:ℚ) from Nat.cast_nonneg _)]
      _ ≤ ∑ _ ∈ U, (2:ℚ)^F * (U.card+2) := by
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro i hi
        rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (D:ℚ) by positivity),
          ← Int.cast_abs, ← Nat.cast_natAbs]
        exact mul_le_mul (by exact_mod_cast ha i hi) (hv₂ i hi) (by positivity) (by positivity)
      _ < _ := by
        rw [sum_const, nsmul_eq_mul, ← mul_assoc]
        exact_mod_cast hD
  have hp : (0:ℚ) < D := by exact_mod_cast (show 0 < D by omega)
  have h : |(z:ℚ)| < 1 := lt_of_mul_lt_mul_left (by simpa using hb : (D:ℚ)*|(z:ℚ)| < D*1) hp.le
  have h' : |z| < 1 := by exact_mod_cast h
  rw [abs_lt] at h'
  rw [hz, show z = 0 by omega, Int.cast_zero]

/-- The rank of the rounding space is bounded between the ranks at
two thresholds, with equality if those ranks agree. -/
theorem close_ranks (hM : U.card * (K*D*H) < M) (hK : M < (2^K)^2)
    (hw : ∀ i ∈ U, (W i).natAbs ≤ H) (hG : K*D ≤ 2^G)
    (hF : U.card * 2^F * (U.card + 2) < D) :
    finrank ℚ (S U W G) ≤ finrank ℚ (closeSpace U W D) ∧
    finrank ℚ (closeSpace U W D) ≤ finrank ℚ (S U W F) := by
  have hl := closeSpace_le (W := W) hF
  letI := Submodule.finiteDimensional_of_le hl
  exact ⟨rank_le_of_close (by omega) hM hK hw hG (fun _ h => Submodule.subset_span h),
    Submodule.finrank_mono hl⟩

theorem close_eq_of_stable (hM : U.card * (K*D*H) < M) (hK : M < (2^K)^2)
    (hw : ∀ i ∈ U, (W i).natAbs ≤ H) (hG : K*D ≤ 2^G)
    (hF : U.card * 2^F * (U.card + 2) < D)
    (he : finrank ℚ (S U W F) ≤ finrank ℚ (S U W G)) :
    closeSpace U W D = S U W F := by
  have hl := closeSpace_le (W := W) hF
  letI := Submodule.finiteDimensional_of_le hl
  obtain ⟨hl₁,hl₂⟩ := close_ranks hM hK hw hG hF
  exact Submodule.eq_of_le_of_finrank_eq hl (le_antisymm hl₂ (he.trans hl₁))

end Bounds.Entropy
