import Bounds.RatioFactor

/-!
# Short recurrences of a finite sequence

Two polynomial recurrences on a sufficiently long interval imply
one dividing both. The proof tracks usable shifts during Euclidean
division. In one division the number of shifts lost is bounded by
the drop in the maximum degree.
-/

namespace Bounds.Ratio
open Polynomial Finset

noncomputable def readAt (W : ℕ → ℤ) (j : ℕ) (p : ℚ[X]) : ℚ :=
  p.sum (fun i a => a * W (i+j))

def Recurs (W : ℕ → ℤ) (K : ℕ) (p : ℚ[X]) : Prop :=
  ∀ j ≤ K, readAt W j p = 0

variable {W : ℕ → ℤ} {j K N : ℕ} {p q : ℚ[X]}

theorem readAt_range (W : ℕ → ℤ) (j : ℕ) (h : p.natDegree < N) :
    readAt W j p = ∑ i ∈ range N, p.coeff i * W (i+j) :=
  p.sum_over_range' (f:=fun i a => a * (W (i+j):ℚ)) (fun _ => zero_mul _) N h

theorem readAt_add (W : ℕ → ℤ) (j : ℕ) (p q : ℚ[X]) :
    readAt W j (p+q) = readAt W j p + readAt W j q :=
  sum_add_index _ _ _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem readAt_C_mul (W : ℕ → ℤ) (j : ℕ) (c : ℚ) (p : ℚ[X]) :
    readAt W j (C c * p) = c * readAt W j p := by
  rw [readAt_range _ _ (lt_of_le_of_lt (natDegree_C_mul_le _ _) (Nat.lt_succ_self _)),
    readAt_range _ _ (Nat.lt_succ_self _),mul_sum]
  exact sum_congr rfl (fun i _ => by rw [coeff_C_mul,mul_assoc])

private theorem readAt_sum (W : ℕ → ℤ) (j : ℕ) (s : Finset ℕ) (f : ℕ → ℚ[X]) :
    readAt W j (∑ i ∈ s, f i) = ∑ i ∈ s, readAt W j (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [readAt]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,readAt_add,ih]

theorem readAt_shift (W : ℕ → ℤ) (j d : ℕ) (p : ℚ[X]) :
    readAt W j (X^d * p) = readAt W (j+d) p := by
  have h : (X^d * p).natDegree < d + (p.natDegree + 1) :=
    natDegree_mul_le.trans_lt (by rw [natDegree_X_pow]; omega)
  rw [readAt_range _ _ h,readAt_range _ _ (Nat.lt_succ_self _),sum_range_add]
  have hz : (∑ i ∈ range d, (X^d * p).coeff i * (W (i+j):ℚ)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [coeff_X_pow_mul',if_neg (not_le.mpr (mem_range.mp hi)),zero_mul]
  rw [hz,zero_add]
  exact sum_congr rfl (fun i _ => by
    rw [Nat.add_comm d i, coeff_X_pow_mul,show i+d+j=i+(j+d) by omega])

theorem Recurs.mult (h : Recurs W K p) (hq : q.natDegree+j ≤ K) :
    readAt W j (q*p) = 0 := by
  nth_rw 1 [q.as_sum_range_C_mul_X_pow]
  rw [sum_mul, readAt_sum]
  apply sum_eq_zero
  intro i hi
  have hi' := mem_range.mp hi
  rw [mul_assoc,readAt_C_mul,readAt_shift,h _ (by omega),mul_zero]

theorem Recurs.mono {D : ℕ} (h : Recurs W K p) (hD : D ≤ K) :
    Recurs W D p := fun _ hj => h _ (hj.trans hD)

private theorem recurs_mod (hp : p ≠ 0) (hp' : p.natDegree ≠ 0)
    (hle : p.natDegree ≤ q.natDegree)
    (ap : Recurs W q.natDegree p) (aq : Recurs W q.natDegree q) :
    Recurs W p.natDegree (q%p) := by
  intro j hj
  have hmod := natDegree_mod_lt q hp'
  have he := EuclideanDomain.mod_add_div q p
  have hdeg : (q / p).natDegree + j ≤ q.natDegree := by
    by_cases hz : q/p = 0
    · rw [hz,natDegree_zero,zero_add]
      exact hj.trans hle
    have hq : (p*(q/p)).natDegree ≤ q.natDegree := by
      rw [show p*(q/p) = q-q%p from eq_sub_of_add_eq' he]
      exact (natDegree_sub_le _ _).trans (max_le le_rfl (hmod.le.trans hle))
    rw [natDegree_mul hp hz] at hq
    omega
  have h := congrArg (readAt W j) he
  rw [readAt_add, mul_comm p (q/p),ap.mult hdeg,aq _ (hj.trans hle),add_zero] at h
  exact h

private theorem common_aux {p q : ℚ[X]} (hp : p ≠ 0) (_hq : q ≠ 0)
    (hle : p.natDegree ≤ q.natDegree)
    (ap : Recurs W q.natDegree p) (aq : Recurs W q.natDegree q) :
    ∃ g : ℚ[X], g ≠ 0 ∧ g ∣ p ∧ g ∣ q ∧ readAt W 0 g = 0 := by
  by_cases hx : p.natDegree = 0
  · refine ⟨p,hp,dvd_refl _,?_,ap 0 (Nat.zero_le _)⟩
    obtain ⟨c,hc⟩ := natDegree_eq_zero.mp hx
    subst p
    apply IsUnit.dvd
    exact (isUnit_iff.mpr ⟨c,isUnit_iff_ne_zero.mpr (by simpa [C_eq_zero] using hp),rfl⟩)
  have he := EuclideanDomain.mod_add_div q p
  by_cases hz : q%p = 0
  · refine ⟨p,hp,dvd_refl _,⟨q/p,?_⟩,ap 0 (Nat.zero_le _)⟩
    rw [hz,zero_add] at he
    exact he.symm
  obtain ⟨g,hg,hg₁,hg₂,hr⟩ := common_aux hz hp (natDegree_mod_lt q hx).le
    (recurs_mod hp hx hle ap aq) (ap.mono hle)
  refine ⟨g,hg,hg₂,?_,hr⟩
  exact he ▸ dvd_add hg₁ (dvd_mul_of_dvd_left hg₂ (q/p))
termination_by p.natDegree
decreasing_by exact natDegree_mod_lt q hx

theorem common_recursion (hp : p ≠ 0) (hq : q ≠ 0)
    (h₁ : p.natDegree ≤ K) (h₂ : q.natDegree ≤ K)
    (ap : Recurs W K p) (aq : Recurs W K q) :
    ∃ g : ℚ[X], g ≠ 0 ∧ g ∣ p ∧ g ∣ q ∧ readAt W 0 g = 0 := by
  rcases le_total p.natDegree q.natDegree with h|h
  · exact common_aux hp hq h (ap.mono h₂) (aq.mono h₂)
  · obtain ⟨g,hg,hg₁,hg₂,hr⟩ := common_aux hq hp h (aq.mono h₁) (ap.mono h₁)
    exact ⟨g,hg,hg₂,hg₁,hr⟩

end Bounds.Ratio
