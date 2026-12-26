import Bounds.EntropyJump

/-! Dimension pays for exact deletion of prescribed jumps, or for a
reduction in scale, or for a combination of the two. A smaller positive
integer trajectory is produced by a finite pigeonhole argument. -/

noncomputable section
namespace Bounds.Entropy
open Finset Module
open scoped Classical

variable {ι : Type} [Fintype ι] {d A h R : ℕ}

/-- Small kernel vector with simultaneous control of a real direction.
Putting `R=0` discards the extra condition and its cardinality cost. -/
theorem short_slice (w : Fin d → ι → ℤ)
    (hw : ∀ i j, (w i j).natAbs ≤ h) (t : Fin d → ℚ)
    (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1)
    (hcard : (2*(d*(A*h))+1)^(Fintype.card ι) * (R*(d*A)+1) < A^d) :
    ∃ c : Fin d → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, (c i).natAbs ≤ A) ∧
      (∀ j, (∑ i, c i * w i j) = 0) ∧
      0 ≤ ∑ i, (c i:ℚ) * t i ∧ R * (∑ i, (c i:ℚ) * t i) < 1 := by
  let B := d*(A*h)
  let I := Icc (-(B:ℤ)) (B:ℤ)
  let m (x : Fin d → Fin A) (j : ι) : ℤ := ∑ i, (x i).val * w i j
  let g (x : Fin d → Fin A) (j : ι) : I := ⟨m x j, mem_Icc.mpr (by
    have hi : (m x j).natAbs ≤ B := small_coord_sum (fun i => hw i j) x
    omega)⟩
  let u (x : Fin d → Fin A) : ℚ := ∑ i, (x i).val * t i
  have hpos (x) : 0 ≤ u x := sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (ht i)
  have hub (x) : R * u x ≤ (↑(R*(d*A)):ℚ) := by
    rw [Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ _ : Fin d, (A:ℚ) := by
        apply sum_le_sum
        intro i _
        exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (ht' i)).trans
          (by exact_mod_cast (x i).isLt.le)
      _ = _ := by simp
  let f (x) : (ι → I) × Fin (R*(d*A)+1) :=
    (g x, ⟨⌊R * u x⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (hub x))⟩)
  have he : I.card = 2*B+1 := by unfold I; rw [Int.card_Icc]; omega
  obtain ⟨x,y,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, he, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hcard)
  wlog hxy : u y ≤ u x generalizing x y with this
  · exact this y x hne.symm heq.symm (le_of_not_ge hxy)
  let c (i : Fin d) : ℤ := (x i).val - (y i).val
  have hc : (∑ i, (c i:ℚ) * t i) = u x - u y := by
    simp [c, sub_mul, sum_sub_distrib, u]
  refine ⟨c, ?_, ?_, ?_, by rw [hc]; exact sub_nonneg.mpr hxy, ?_⟩
  · by_contra! ht
    exact hne (funext fun i => Fin.ext (by have h := ht i; unfold c at h; omega))
  · intro i
    have := (x i).isLt
    have := (y i).isLt
    unfold c
    omega
  · intro j
    have h : m x j = m y j := congrArg Subtype.val (congrFun (congrArg Prod.fst heq) j)
    simp only [c, sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr h
  · have h : ⌊R * u x⌋₊ = ⌊R * u y⌋₊ := congrArg Fin.val (congrArg Prod.snd heq)
    have hx := Nat.lt_floor_add_one ((R:ℚ) * u x)
    rw [h] at hx
    rw [hc,mul_sub]
    linarith only [hx,Nat.floor_le (mul_nonneg (Nat.cast_nonneg R) (hpos y))]

variable {U : Finset ℕ} {W : ℕ → ℤ} {a p q : ℕ → ℕ} {D T F n : ℕ}

private lemma positive_combo {v : ℕ → ℚ} {t : ℚ}
    (hn : v ≠ 0) (hout : ∀ j, j ∉ U → v j = 0) (hint : ∀ j ∈ U, ∃ z : ℤ, v j = z)
    (he : ∀ j ∈ U, D * |t * W j - v j| ≤ d * (A:ℚ) * (U.card+2))
    (ht : 0 ≤ t) (hw : ∀ i ∈ U, 0 < W i)
    (hT : ∀ i ∈ U, ∀ j ∈ U, (W j).natAbs ≤ T * (W i).natAbs)
    (hD : (T+1)*(d*A*(U.card+2)) < D) :
    0 < t ∧ ∀ i ∈ U, 0 < v i := by
  have he' (j : ℕ) (hj : j ∈ U) : |t * W j - v j| < 1 := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg D : 0 ≤ (D:ℚ))
    rw [mul_one]
    exact (he _ hj).trans_lt (by exact_mod_cast
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos T)).trans_lt hD)
  have hp (i : ℕ) (hi : i ∈ U) : 0 < v i := by
    have hz : v i ≠ 0 := fun h => hn (from_anchor hout hint he hi h (hT _ hi) hD)
    obtain ⟨z,hz'⟩ := hint _ hi
    have ht' := (abs_lt.mp (he' i hi)).2
    have hw' : 0 ≤ t * W i := mul_nonneg ht (by exact_mod_cast (hw i hi).le)
    have h : (-1:ℚ) < z := by linarith only [ht',hw',hz']
    have h' : -1 < z := by exact_mod_cast h
    have h₀ : z ≠ 0 := fun h => hz (by rw [hz',h,Int.cast_zero])
    rw [hz']
    exact_mod_cast (show (0:ℤ) < z by omega)
  refine ⟨lt_of_le_of_ne ht ?_,hp⟩
  intro heq
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hi' : i ∈ U := by by_contra h; exact hi (hout i h)
  obtain ⟨z,hz⟩ := hint i hi'
  have h := he' i hi'
  rw [← heq, zero_mul, zero_sub, abs_neg, hz] at h
  have h₁ : |z| < 1 := by exact_mod_cast h
  have h₂ : 0 < z := by exact_mod_cast (hz ▸ hp i hi' : (0:ℚ) < z)
  exact h₁.not_ge (Int.one_le_abs h₂.ne')

private lemma jump_bound_combo {b : Fin d → ℕ → ℚ} {c : Fin d → ℤ}
    (hc : ∀ i, (c i).natAbs ≤ A)
    (hb : ∀ i : Fin d, ∀ j : Fin n, ∃ z : ℤ, jump n a p q (b i) j = z ∧ z.natAbs ≤ h)
    (j : Fin n) :
    |jump n a p q (∑ i, (c i:ℚ) • b i) j| ≤ d*(A:ℚ)*h := by
  simp only [map_sum, sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin d, (A:ℚ)*h := by
      apply sum_le_sum
      intro i _
      obtain ⟨z,hz,hz'⟩ := hb i j
      rw [hz,abs_mul,← Int.cast_abs,← Int.cast_abs,← Nat.cast_natAbs,← Nat.cast_natAbs]
      exact mul_le_mul (by exact_mod_cast hc i) (by exact_mod_cast hz') (by positivity) (by positivity)
    _ = _ := by simp [mul_assoc]

/-- With enough close directions, one can erase any prescribed set
of jumps and optionally reduce the scale. No new jumps occur at
small exact edges. `Y` is another integer trajectory. Realizing such a trajectory as a path
in the original Collatz graph is a separate question. -/
theorem sparse_prune {E : Finset (Fin n)} (ha : ∀ i ≤ n, a i ∈ U)
    (hw : ∀ i ∈ U, 0 < W i)
    (hT : ∀ i ∈ U, ∀ j ∈ U, (W j).natAbs ≤ T * (W i).natAbs)
    (hD : (T+1)*(d*A*(U.card+2)) < D) (hF : U.card * 2^F * (U.card + 2) < D)
    (hd : finrank ℚ (closeSpace U W D) = d)
    (hcard : (2*(d*(A*h))+1)^E.card * (R*(d*A)+1) < A^d)
    (hj : ∀ i < n,
      D * |q i * (W (a (i+1)):ℚ) - p i * W (a i)| +
        (q i + (p i:ℚ)) * (U.card+2) ≤ D * (h:ℚ)) :
    ∃ (Y : ℕ → ℤ) (t : ℚ), 0 < t ∧ t ≤ d*(A:ℚ) ∧ R*t < 1 ∧
      (∀ i ∈ U, 0 < Y i ∧ D * |t * W i - Y i| ≤ d*(A:ℚ)*(U.card+2)) ∧
      (fun i => (Y i:ℚ)) ∈ S U W F ∧
      (∀ i < n, (q i * Y (a (i+1)) - p i * Y (a i)).natAbs ≤ d*A*h) ∧
      (∀ i : Fin n, i ∈ E ∨ ((q i:ℚ) * W (a (i.val+1)) = p i * W (a i) ∧
        (q i + p i) * (U.card+2) < D) → q i * Y (a (i.val+1)) = p i * Y (a i)) := by
  letI : FiniteDimensional ℚ (Submodule.span ℚ {v | Close U W D v}) :=
    Submodule.finiteDimensional_of_le (closeSpace_le (W := W) hF)
  obtain ⟨b,hb,hb'⟩ := independent_subset (C := {v | Close U W D v}) hd
  have hclose (i : Fin d) : Close U W D (b i) := hb' i
  choose u hu hu' he using fun i => (hclose i).2.2
  have hsmall (i : Fin d) (j : Fin n) :
      ∃ z : ℤ, jump n a p q (b i) j = z ∧ z.natAbs ≤ h := by
    obtain ⟨z,hz,hsize⟩ := close_jump_bound (p := p) (q := q) (hclose i) j
      (ha _ j.isLt.le) (ha _ j.isLt)
    have hd' : (0:ℚ) < D := by exact_mod_cast (show 0 < D by omega)
    have hz' := le_of_mul_le_mul_left (hsize.trans (hj _ j.isLt)) hd'
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at hz'
    exact ⟨z,hz,by exact_mod_cast hz'⟩
  choose w hw₀ hw₁ using hsmall
  obtain ⟨c, hc, hc', heq, hpos, hlt⟩ := short_slice
    (fun i (j : E) => w i j) (fun i j => hw₁ i j) u hu hu' (R := R) (A := A)
    (by simpa using hcard)
  let v := ∑ i, (c i:ℚ) • b i
  let t := ∑ i, (c i:ℚ) * u i
  have hn : v ≠ 0 := by
    intro hz
    obtain ⟨i,hi⟩ := hc
    have h : (c i:ℚ) = 0 := Fintype.linearIndependent_iff.mp hb _ hz i
    exact hi (by exact_mod_cast h)
  obtain ⟨hout,hint,hbound,herr⟩ := close_small hclose hc' u hu hu' he
  obtain ⟨ht,hv⟩ := positive_combo hn hout hint herr hpos hw hT hD
  have hm : v ∈ closeSpace U W D := by
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hb' i))
  have hi (i : ℕ) : ∃ y : ℤ, v i = y := by
    by_cases hi : i ∈ U
    · exact hint i hi
    · exact ⟨0, (hout _ hi).trans Int.cast_zero.symm⟩
  choose Y hY using hi
  have he' : (fun i => (Y i:ℚ)) = v := funext fun i => (hY i).symm
  refine ⟨Y,t,ht,(le_abs_self _).trans hbound,hlt,?_,he'.symm ▸ closeSpace_le hF hm,?_,?_⟩
  · intro i hi
    have h : (0:ℚ) < Y i := (hv i hi).trans_eq (hY i)
    exact ⟨by exact_mod_cast h, by rw [← hY]; exact herr _ hi⟩
  · intro i hi
    have h : |(q i:ℚ) * v (a (i+1)) - p i * v (a i)| ≤ d*(A:ℚ)*h :=
      jump_bound_combo hc' (fun i j => ⟨w i j,hw₀ i j,hw₁ i j⟩) ⟨i,hi⟩
    rw [hY,hY] at h
    rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs]
    exact_mod_cast h
  · intro i hi
    have hz : jump n a p q v i = 0 := by
      rcases hi with h | ⟨he',hs⟩
      · simp only [v,map_sum,sum_apply,map_smul, Pi.smul_apply, smul_eq_mul, hw₀]
        exact_mod_cast heq ⟨i,h⟩
      · exact sub_eq_zero.mpr (exact_edge (a := fun j => a (i.val+j)) (p := fun _ => p i)
          (q := fun _ => q i) (ha _ i.isLt.le) (ha _ i.isLt) he' hs hm)
    have h : (q i:ℚ) * v (a (i.val+1)) = p i * v (a i) := sub_eq_zero.mp hz
    rw [hY,hY] at h
    exact_mod_cast h

/-- A local count at any length, including intervals too short for
`jump_count`. Here `R` is large enough that a factor-`R` contraction
would be smaller than the accumulated denominator. -/
theorem jump_profile {E : Finset (Fin n)} (ha : ∀ i ≤ n, a i ∈ U)
    (hcop : Nat.Coprime (∏ i ∈ range n, q i) (∏ i ∈ range n, p i))
    (hw : ∀ i ∈ U, 0 < W i)
    (hT : ∀ i ∈ U, ∀ j ∈ U, (W j).natAbs ≤ T * (W i).natAbs)
    (hD : (T+1)*(d*A*(U.card+2)) < D) (hF : U.card * 2^F * (U.card + 2) < D)
    (hd : finrank ℚ (closeSpace U W D) = d)
    (hj : ∀ i < n,
      D * |q i * (W (a (i+1)):ℚ) - p i * W (a i)| +
        (q i + (p i:ℚ)) * (U.card+2) ≤ D * (h:ℚ))
    (he : ∀ i : Fin n, i ∉ E → (q i:ℚ) * W (a (i.val+1)) = p i * W (a i) ∧
      (q i + p i) * (U.card+2) < D)
    (hR : 0 < R)
    (hq : (W (a 0):ℚ) + R ≤ R * (↑(∏ i ∈ range n, q i):ℚ)) :
    A^d ≤ (2*(d*(A*h))+1)^E.card * (R*(d*A)+1) := by
  by_contra! hcard
  obtain ⟨Y,t,_,_,ht,hY,_,_,hjump⟩ := sparse_prune ha hw hT hD hF hd hcard hj
  have hz : jump n a p q (fun i => (Y i:ℚ)) = 0 := by
    funext i
    have h : (q i:ℚ) * Y (a (i.val+1)) = p i * Y (a i) := by
      exact_mod_cast hjump i (or_iff_not_imp_left.mpr (he i))
    exact sub_eq_zero.mpr h
  have hdvd := jump_dvd hz (z := Y (a 0)) (z' := Y (a n)) rfl rfl hcop
  obtain ⟨hy,hy'⟩ := hY _ (ha 0 (by omega))
  have hlo : (↑(∏ i ∈ range n, q i):ℚ) ≤ Y (a 0) := by
    have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hy.ne') hdvd
    rw [← abs_of_pos (show (0:ℚ) < Y (a 0) by exact_mod_cast hy), ← Int.cast_abs,
      ← Nat.cast_natAbs]
    exact_mod_cast h
  have h₁ : |t * W (a 0) - Y (a 0)| < 1 := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg D : 0 ≤ (D:ℚ))
    rw [mul_one]
    exact hy'.trans_lt (by exact_mod_cast
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos T)).trans_lt hD)
  have h₂ : (Y (a 0):ℚ) < t * W (a 0) + 1 := by
    linarith only [(abs_lt.mp h₁).1]
  have h₃ : (R:ℚ) * Y (a 0) < W (a 0) + (R:ℚ) := by
    apply (mul_lt_mul_of_pos_left h₂ (by exact_mod_cast hR : (0:ℚ) < R)).trans
    rw [mul_add, ← mul_assoc, mul_one]
    exact add_lt_add_left (mul_lt_of_lt_one_left
      (by exact_mod_cast hw _ (ha 0 (by omega))) ht) _
  exact h₃.not_ge (hq.trans (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _)))

end Bounds.Entropy
