import Bounds.EntropyJumpKernel

/-! Rank survives observation through jumps along a path, under explicit
smallness, integrality and height conditions. The edge multipliers can
vary so that sparse observations and nonuniform gaps are allowed. -/

noncomputable section
namespace Bounds.Entropy
open Finset Module
open scoped Classical

variable {U : Finset ℕ} {W : ℕ → ℤ} {D H T d A m n : ℕ} {a p q : ℕ → ℕ}

private lemma zero_of_small {x : ℚ} (hz : ∃ z : ℤ, x = z) (hx : |x| < 1) : x = 0 := by
  obtain ⟨z, rfl⟩ := hz
  have h : |z| < 1 := by exact_mod_cast hx
  rw [abs_lt] at h
  rw [show z = 0 by omega, Int.cast_zero]

lemma close_small {b : Fin d → ℕ → ℚ} (hb : ∀ i, Close U W D (b i))
    {c : Fin d → ℤ} (hc : ∀ i, (c i).natAbs ≤ A)
    (t : Fin d → ℚ) (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1)
    (he : ∀ i j, j ∈ U → D * |t i * W j - b i j| ≤ (U.card:ℚ)+2) :
    let v := ∑ i, (c i:ℚ) • b i
    let u := ∑ i, (c i:ℚ) * t i
    (∀ j, j ∉ U → v j = 0) ∧ (∀ j ∈ U, ∃ z : ℤ, v j = z) ∧
      |u| ≤ d * (A:ℚ) ∧
        ∀ j ∈ U, D * |u * W j - v j| ≤ d * (A:ℚ) * (U.card+2) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    simp [sum_apply, fun i => (hb i).1 j hj]
  · intro j hj
    choose z hz using fun i => (hb i).2.1 j hj
    exact ⟨∑ i, c i * z i, by simp [sum_apply, hz]⟩
  · apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin d, (A:ℚ) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (ht i), ← Int.cast_abs, ← Nat.cast_natAbs]
        exact (mul_le_of_le_one_right (by positivity) (ht' i)).trans (by exact_mod_cast hc i)
      _ = _ := by simp
  · intro j hj
    rw [← abs_of_nonneg (Nat.cast_nonneg D : 0 ≤ (D:ℚ)), ← abs_mul]
    simp only [sum_mul, sum_apply, Pi.smul_apply, smul_eq_mul, ← sum_sub_distrib, mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin d, (A:ℚ) * (U.card+2) := by
        apply sum_le_sum
        intro i _
        rw [show D * ((c i:ℚ) * t i * W j - c i * b i j) =
          c i * (D * (t i * W j - b i j)) by ring, abs_mul, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg D : 0 ≤ (D:ℚ)), ← Int.cast_abs, ← Nat.cast_natAbs]
        exact mul_le_mul (by exact_mod_cast hc i) (he i j hj) (by positivity) (by positivity)
      _ = _ := by simp [mul_assoc]

/-- A signed vector near a common multiple of the sample is determined
by a single anchor if it vanishes there and the relative precision is
sufficient across all coordinates. -/
lemma from_anchor {v : ℕ → ℚ} {t : ℚ} {i : ℕ}
    (hout : ∀ j, j ∉ U → v j = 0) (hint : ∀ j ∈ U, ∃ z : ℤ, v j = z)
    (he : ∀ j ∈ U, D * |t * W j - v j| ≤ d * (A:ℚ) * (U.card+2))
    (hi : i ∈ U) (hz : v i = 0)
    (hw : ∀ j ∈ U, (W j).natAbs ≤ T * (W i).natAbs)
    (hD : (T+1)* (d*A*(U.card+2)) < D) : v = 0 := by
  have hD' : (0:ℚ) < D := by exact_mod_cast (show 0 < D by omega)
  funext j
  by_cases hj : j ∈ U
  · have hi' := he i hi
    rw [hz, sub_zero] at hi'
    have hb : D * |t * W j| ≤ T * (D * |t * W i|) := by
      rw [abs_mul, abs_mul, ← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs,
        ← Nat.cast_natAbs]
      rw [show T * ((D:ℚ) * (|t| * ((W i).natAbs:ℚ))) =
        D * (|t| * (T * (W i).natAbs)) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hw j hj) (abs_nonneg _)) hD'.le
    apply zero_of_small (hint j hj)
    apply lt_of_mul_lt_mul_left _ hD'.le
    rw [mul_one]
    calc
      _ = (D:ℚ) * |t * W j - (t * W j - v j)| := by rw [sub_sub_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_sub _ _) hD'.le
      _ ≤ ((T:ℚ)+1) * (d * (A:ℚ) * (U.card+2)) := by
        rw [mul_add, add_mul, one_mul]
        exact add_le_add (hb.trans (mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg _))) (he j hj)
      _ < _ := by exact_mod_cast hD
  · exact hout j hj

/-- Jumps are taken in the direction `a i → a (i+1)` with
quotient `p i / q i`. -/
def jump (n : ℕ) (a p q : ℕ → ℕ) : (ℕ → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun v i := q i * v (a (i.val+1)) - p i * v (a i)
  map_add' := by intros; ext; simp; ring
  map_smul' := by intros; ext; simp; ring

private lemma jump_zero {v : ℕ → ℚ} (hz : jump n a p q v = 0) :
    (∏ i ∈ range n, (q i:ℚ)) * v (a n) = (∏ i ∈ range n, (p i:ℚ)) * v (a 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : jump n a p q v = 0 := funext fun i => congrFun hz i.castSucc
    have h : (q n:ℚ) * v (a (n+1)) = p n * v (a n) :=
      sub_eq_zero.mp (congrFun hz (Fin.last n))
    rw [prod_range_succ, prod_range_succ, mul_assoc, h, mul_left_comm, ih he]
    ring

private lemma jump_dvd {v : ℕ → ℚ} {z z' : ℤ}
    (hz : jump n a p q v = 0) (hv : v (a 0) = z) (hv' : v (a n) = z')
    (hc : Nat.Coprime (∏ i ∈ range n, q i) (∏ i ∈ range n, p i)) :
    (∏ i ∈ range n, q i) ∣ z.natAbs := by
  have he := jump_zero hz
  rw [hv,hv'] at he
  have h : (↑(∏ i ∈ range n, q i):ℤ) * z' = ↑(∏ i ∈ range n, p i) * z := by
    exact_mod_cast he
  apply hc.dvd_of_dvd_mul_left
  have h' := congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h'
  exact ⟨_, h'.symm⟩

/-- The integrality of a close rounding keeps its jumps small even
when individual edge multipliers are large. -/
theorem close_jump_bound {v : ℕ → ℚ} (hv : Close U W D v) (i : Fin n)
    (hi : a i ∈ U) (hj : a (i.val+1) ∈ U) :
    ∃ z : ℤ, jump n a p q v i = z ∧
      D * |(z:ℚ)| ≤ D * |q i * (W (a (i.val+1)):ℚ) - p i * W (a i)| +
        (q i + (p i:ℚ)) * (U.card+2) := by
  obtain ⟨_,hint,t,ht,ht',he⟩ := hv
  obtain ⟨x,hx⟩ := hint _ hi
  obtain ⟨y,hy⟩ := hint _ hj
  let j := i.val+1
  let z := (q i:ℤ)*y - p i*x
  have hz : jump n a p q v i = z := by simp [jump, hx, hy, z]
  refine ⟨z,hz,?_⟩
  let s := q i * (W (a j):ℚ) - p i * W (a i)
  have h : (z:ℚ) = t*s - (q i * (t * W (a j) - v (a j)) -
      p i * (t * W (a i) - v (a i))) := by
    simp only [← hz, jump, LinearMap.coe_mk, AddHom.coe_mk, s, j]
    ring
  rw [h]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg _)
    _ ≤ D * |s| + (D:ℚ) * (q i * |t * W (a j) - v (a j)| +
          p i * |t * W (a i) - v (a i)|) := by
      rw [mul_add]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [abs_mul, abs_of_nonneg ht]
        exact mul_le_of_le_one_left (abs_nonneg _) ht'
      · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply (abs_sub _ _).trans
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (q i) : 0 ≤ (q i:ℚ)),
          abs_of_nonneg (Nat.cast_nonneg (p i) : 0 ≤ (p i:ℚ))]
    _ ≤ _ := by
      rw [mul_add, mul_left_comm (D:ℚ) (q i:ℚ), mul_left_comm (D:ℚ) (p i:ℚ), add_mul]
      exact add_le_add le_rfl (add_le_add
        (mul_le_mul_of_nonneg_left (he _ hj) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (he _ hi) (Nat.cast_nonneg _)))

private lemma short_jump_zero {b : Fin d → ℕ → ℚ} (hb : ∀ i, Close U W D (b i))
    {c : Fin d → ℤ} (hc : ∀ i, (c i).natAbs ≤ A)
    (ha : ∀ i ≤ n, a i ∈ U)
    (hcop : Nat.Coprime (∏ i ∈ range n, q i) (∏ i ∈ range n, p i))
    (hw : (W (a 0)).natAbs ≤ H) (ht : ∀ j ∈ U, (W j).natAbs ≤ T * (W (a 0)).natAbs)
    (hD : (T+1)*(d*A*(U.card+2)) < D)
    (hq : d*A*H + 1 ≤ ∏ i ∈ range n, q i)
    (hz : jump n a p q (∑ i, (c i:ℚ) • b i) = 0) :
    (∑ i, (c i:ℚ) • b i) = 0 := by
  let v := ∑ i, (c i:ℚ) • b i
  choose T₀ ht₀ ht₁ he₀ using fun i => (hb i).2.2
  let t := ∑ i, (c i:ℚ) * T₀ i
  obtain ⟨hout,hint,ht',he⟩ := close_small hb hc T₀ ht₀ ht₁ he₀
  have hi := ha 0 (Nat.zero_le n)
  obtain ⟨z,hz'⟩ := hint _ hi
  obtain ⟨z',hz''⟩ := hint _ (ha _ le_rfl)
  have hdvd := jump_dvd hz hz' hz'' hcop
  have he' := he _ hi
  rw [hz'] at he'
  have hh : d*A*(U.card+2) < D :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hD
  have hx : |t * W (a 0) - z| < 1 := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg D : 0 ≤ (D:ℚ))
    rw [mul_one]
    exact he'.trans_lt (by exact_mod_cast hh)
  have hsize : |(z:ℚ)| < d*(A:ℚ)*H+1 := by
    calc
      _ = |t * W (a 0) - (t * W (a 0) - z)| := by rw [sub_sub_cancel]
      _ ≤ _ := abs_sub _ _
      _ < _ := by
        rw [abs_mul, ← Int.cast_abs, ← Nat.cast_natAbs]
        exact add_lt_add_of_le_of_lt (mul_le_mul ht' (by exact_mod_cast hw)
          (by positivity) (by positivity)) hx
  rw [← Int.cast_abs, ← Nat.cast_natAbs] at hsize
  have hz0 : z = 0 := by
    have hlt : z.natAbs < d*A*H + 1 := by exact_mod_cast hsize
    by_contra hn
    exact (hlt.trans_le hq).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdvd)
  rw [hz0, Int.cast_zero] at hz'
  exact from_anchor hout hint he hi hz' ht hD

variable {h F G K M : ℕ}

/-- Every sufficiently long path of bounded jumps detects full rank.
No constancy of rank across thresholds or subwindows is needed. -/
theorem jump_rank (ha : ∀ i ≤ n, a i ∈ U)
    (hcop : Nat.Coprime (∏ i ∈ range n, q i) (∏ i ∈ range n, p i))
    (hw : (W (a 0)).natAbs ≤ H) (ht : ∀ j ∈ U, (W j).natAbs ≤ T * (W (a 0)).natAbs)
    (hd : finrank ℚ (closeSpace U W D) = d)
    (hA : (2*d*h+1)^d < A)
    (hD : (T+1)*(d*A*(U.card+2)) < D) (hF : U.card * 2^F * (U.card + 2) < D)
    (hq : d*A*H + 1 ≤ ∏ i ∈ range n, q i)
    (hj : ∀ i < n,
      D * |q i * (W (a (i+1)):ℚ) - p i * W (a i)| +
        (q i + (p i:ℚ)) * (U.card+2) ≤ D * (h:ℚ)) :
    finrank ℚ ((closeSpace U W D).map (jump n a p q)) = d := by
  letI := Submodule.finiteDimensional_of_le (closeSpace_le (W := W) hF)
  refine le_antisymm ((Submodule.finrank_map_le _ _).trans_eq hd) ?_
  letI : FiniteDimensional ℚ (Submodule.span ℚ {v | Close U W D v}) :=
    Submodule.finiteDimensional_of_le (closeSpace_le (W := W) hF)
  apply rank_from_short_tests (jump n a p q) (C := {v | Close U W D v}) hd hA
  · intro x hx i
    obtain ⟨z,hz,hsize⟩ := close_jump_bound (p := p) (q := q) hx i
      (ha _ i.isLt.le) (ha _ i.isLt)
    have hd' : (0:ℚ) < D := by exact_mod_cast (show 0 < D by omega)
    have hz' := le_of_mul_le_mul_left (hsize.trans (hj _ i.isLt)) hd'
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at hz'
    exact ⟨z,hz,by exact_mod_cast hz'⟩
  · exact fun b hb c hc => short_jump_zero hb hc ha hcop hw ht hD hq

/-- On a sufficiently small exact edge, every close rounding obeys
the exact ratio. This implication passes to their span. -/
theorem exact_edge (hi : a 0 ∈ U) (hj : a 1 ∈ U)
    (he : (q 0:ℚ) * W (a 1) = p 0 * W (a 0))
    (hs : (q 0 + p 0) * (U.card+2) < D)
    {v : ℕ → ℚ} (hv : v ∈ closeSpace U W D) :
    (q 0:ℚ) * v (a 1) = p 0 * v (a 0) := by
  have hl : closeSpace U W D ≤ LinearMap.ker (jump 1 a p q) := by
    apply Submodule.span_le.mpr
    intro x hx
    apply LinearMap.mem_ker.mpr
    funext i
    obtain rfl := Subsingleton.elim i (0 : Fin 1)
    obtain ⟨z, hz, hb⟩ := close_jump_bound (p := p) (q := q) hx
      (0 : Fin 1) hi hj
    apply zero_of_small ⟨z,hz⟩
    rw [hz]
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg D : 0 ≤ (D:ℚ))
    simp only [Fin.val_zero, he, sub_self, abs_zero, mul_zero, zero_add] at hb
    rw [mul_one]
    exact hb.trans_lt (by exact_mod_cast hs)
  exact sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp (hl hv)) (0 : Fin 1))

private lemma rank_le_support {ι : Type} {V : Submodule ℚ (ι → ℚ)}
    [FiniteDimensional ℚ V] {E : Finset ι} (h : ∀ v ∈ V, ∀ i ∉ E, v i = 0) :
    finrank ℚ V ≤ E.card := by
  let f : V →ₗ[ℚ] (E → ℚ) :=
    { toFun := fun x i => x.val i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ E
    · exact congrFun he ⟨i,hi⟩
    · rw [h _ x.property _ hi, h _ y.property _ hi]
  simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

/-- The number of exceptional edges in every sufficiently long path
is at least the short-relation dimension. -/
theorem jump_count {E : Finset (Fin n)} (ha : ∀ i ≤ n, a i ∈ U)
    (hcop : Nat.Coprime (∏ i ∈ range n, q i) (∏ i ∈ range n, p i))
    (hw : ∀ i ∈ U, (W i).natAbs ≤ H) (ht : ∀ j ∈ U, (W j).natAbs ≤ T * (W (a 0)).natAbs)
    (hd : finrank ℚ (closeSpace U W D) = d)
    (hA : (2*d*h+1)^d < A)
    (hD : (T+1)*(d*A*(U.card+2)) < D) (hF : U.card * 2^F * (U.card + 2) < D)
    (hM : U.card * (K*D*H) < M) (hK : M < (2^K)^2) (hG : K*D ≤ 2^G)
    (hq : d*A*H + 1 ≤ ∏ i ∈ range n, q i)
    (hj : ∀ i < n,
      D * |q i * (W (a (i+1)):ℚ) - p i * W (a i)| +
        (q i + (p i:ℚ)) * (U.card+2) ≤ D * (h:ℚ))
    (he : ∀ i : Fin n, i ∉ E → (q i:ℚ) * W (a (i.val+1)) = p i * W (a i) ∧
      (q i + p i) * (U.card+2) < D) :
    finrank ℚ (S U W G) ≤ E.card := by
  letI := Submodule.finiteDimensional_of_le (closeSpace_le (W := W) hF)
  have hr := jump_rank ha hcop (hw _ (ha 0 (by omega))) ht hd hA hD hF hq hj
  apply ((close_ranks hM hK hw hG hF).1.trans_eq hd).trans
  rw [← hr]
  apply rank_le_support
  intro v hv i hi
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
  apply sub_eq_zero.mpr
  exact exact_edge (a := fun j => a (i.val+j)) (p := fun _ => p i) (q := fun _ => q i)
    (ha _ i.isLt.le) (ha _ i.isLt) (he i hi).1 (he i hi).2 hx

end Bounds.Entropy
