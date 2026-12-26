import Bounds.DensityTrace

/-! Elementary counting tools for finite intervals, including a union
bound without disjointness and a transfer from complete blocks. -/

noncomputable section
namespace Bounds.Density
open RelaxedCollatz Real Finset Filter
open scoped Classical

/-- Number of integers in [0,N) where P holds, as a real number. -/
def mass (N : ℕ) (P : ℕ → Prop) : ℝ := ((range N).filter P).card

theorem mass_eq (N : ℕ) (P : ℕ → Prop) :
    mass N P = ∑ x ∈ range N, if P x then (1:ℝ) else 0 := by
  rw [mass,sum_boole]

theorem mass_nonneg (N : ℕ) (P : ℕ → Prop) : 0 ≤ mass N P := by
  unfold mass
  positivity

theorem mass_le (N : ℕ) (P : ℕ → Prop) : mass N P ≤ N := by
  unfold mass
  exact_mod_cast (card_filter_le _ _).trans (card_range _).le

theorem mass_mono {N M : ℕ} {P Q : ℕ → Prop} (hNM : N ≤ M)
    (h : ∀ x, x < N → P x → Q x) : mass N P ≤ mass M Q := by
  unfold mass
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨range_mono hNM hx, h _ (mem_range.mp hx) hp⟩

theorem mass_or (N : ℕ) (P Q : ℕ → Prop) :
    mass N (fun x => P x ∨ Q x) ≤ mass N P + mass N Q := by
  rw [mass_eq,mass_eq,mass_eq,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases h : P x <;> by_cases g : Q x <;> simp [h,g]

theorem mass_small (N M : ℕ) : mass N (fun x => x < M) ≤ M := by
  apply le_trans _ (mass_le M fun _ => True)
  unfold mass
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  simp only [mem_filter,mem_range] at *
  exact ⟨hx.2,trivial⟩

theorem mass_union {N H : ℕ} {P : ℕ → Prop} (Q : ℕ → ℕ → Prop)
    (h : ∀ x, x < N → P x → ∃ i < H, Q i x) :
    mass N P ≤ ∑ i ∈ range H, mass N (Q i) := by
  simp_rw [mass_eq]
  rw [sum_comm]
  refine sum_le_sum fun x hx => ?_
  split
  next hp =>
    obtain ⟨i,hi,hq⟩ := h x (mem_range.mp hx) hp
    apply le_trans _ (single_le_sum (f := fun j => if Q j x then (1:ℝ) else 0)
           (fun j _ => by dsimp; split <;> norm_num) (mem_range.mpr hi))
    simp [hq]
  next => exact sum_nonneg fun _ _ => by split <;> norm_num

theorem mass_bind {N H : ℕ} {P : ℕ → Prop} (Q : ℕ → ℕ → Prop)
    (h : ∀ x, x < N → P x → ∃ i < H, Q i x)
    {r : ℝ} (hq : ∀ i < H, mass N (Q i) ≤ r) :
    mass N P ≤ H * r := by
  apply (mass_union Q h).trans
  simpa [nsmul_eq_mul] using sum_le_card_nsmul (range H) (fun i => mass N (Q i)) r
    (fun i hi => hq i (mem_range.mp hi))

theorem mass_zero {N : ℕ} {P : ℕ → Prop} (h : ∀ x, x < N → ¬ P x) :
    mass N P = 0 := by
  rw [mass_eq]
  exact sum_eq_zero fun x hx => if_neg (h x (mem_range.mp hx))

theorem sum_even_odd (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (2*n), f i =
      (∑ i ∈ range n, f (2*i)) + ∑ i ∈ range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ _ (2*n+1), sum_range_succ _ (2*n), ih,
        sum_range_succ, sum_range_succ]
    ring

theorem mass_blocks {m : ℕ} {P : ℕ → Prop} {r : ℝ}
    (h : ∀ A, mass m (fun i => P (A+i)) ≤ m*r) (k : ℕ) :
    mass (m*k) P ≤ (m*k : ℕ)*r := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [Nat.mul_succ,mass_eq,sum_range_add]
    have h' := h (m*k)
    rw [mass_eq] at ih h'
    rw [Nat.cast_add,add_mul]
    exact add_le_add ih h'

/-- Complete any interval starting at zero by adding a single
block at its right boundary. -/
theorem mass_complete {m N : ℕ} {P : ℕ → Prop} {r : ℝ} (hm : 0 < m)
    (hr : 0 ≤ r) (h : ∀ A, mass m (fun i => P (A+i)) ≤ m*r) :
    mass N P ≤ (N+(m : ℝ))*r := by
  have hN := Nat.lt_mul_div_succ N hm
  apply (mass_mono (P := P) (Q := P) hN.le fun _ _ h => h).trans
  apply (mass_blocks h _).trans
  apply mul_le_mul_of_nonneg_right _ hr
  exact_mod_cast show m * (N/m+1) ≤ N+m by rw [Nat.mul_succ]; gcongr; exact Nat.mul_div_le N m

theorem mass_tilt {N : ℕ} {P : ℕ → Prop} (f : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ f i) {w : ℝ} (h : ∀ i, i < N → P i → w ≤ f i) :
    mass N P * w ≤ ∑ i ∈ range N, f i := by
  rw [mass_eq,sum_mul]
  apply sum_le_sum
  intro i hi
  split
  · rw [one_mul]
    exact h i (mem_range.mp hi) (by assumption)
  · rw [zero_mul]
    exact hf i


theorem mass_fibres {N M : ℕ} {P B : ℕ → Prop} (Q : ℕ → ℕ → Prop)
    (h : ∀ x, x < N → P x → ∃ y < M, B y ∧ Q y x)
    {r : ℝ} (hq : ∀ y < M, mass N (Q y) ≤ r) :
    mass N P ≤ mass M B * r := by
  apply (mass_union (fun y x => B y ∧ Q y x) h).trans
  rw [mass_eq M B,sum_mul]
  apply sum_le_sum
  intro y hy
  by_cases hB : B y
  · simp only [hB,true_and,if_true,one_mul]
    exact hq y (mem_range.mp hy)
  rw [if_neg hB,zero_mul]
  exact le_of_eq (mass_zero fun x _ hx => hB hx.1)

theorem mass_width {N : ℕ} {P : ℕ → Prop} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i j, P i → P j → (j:ℝ) ≤ i + d) :
    mass N P ≤ d + 1 := by
  by_cases he : ∃ x, P x
  · let z := Nat.find he
    have hz : P z := Nat.find_spec he
    have hmin : ∀ i, P i → z ≤ i := fun i hi => Nat.find_min' he hi
    have hcard : #((range N).filter P) ≤ #(range (⌊d⌋₊ + 1)) := by
      apply card_le_card_of_injOn (fun i => i-z)
      · intro i hi
        have hp := (mem_filter.mp (mem_coe.mp hi)).2
        apply mem_range.mpr
        apply Nat.lt_succ_of_le
        apply Nat.le_floor
        rw [Nat.cast_sub (hmin i hp)]
        linarith only [h z i hz hp]
      intro i hi j hj hij
      have hi' := hmin i (mem_filter.mp (mem_coe.mp hi)).2
      have hj' := hmin j (mem_filter.mp (mem_coe.mp hj)).2
      dsimp at hij
      omega
    rw [card_range] at hcard
    unfold mass
    refine (Nat.cast_le.mpr hcard).trans ?_
    push_cast
    exact add_le_add_left (Nat.floor_le hd) _
  rw [mass_zero (fun i _ hp => he ⟨i,hp⟩)]
  positivity

end Bounds.Density
