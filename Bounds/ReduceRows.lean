import Bounds.Narrow
import Mathlib.Order.Interval.Finset.Nat

/-! Separating a largest scale gives an exact rank drop on each smaller
cell. Widths are chosen before partitioning the exponents. -/
namespace Bounds.Compression
open Finset

variable {J K L w A D : ℕ} {T : Table J} {s : Finset (Fin J)}
    {rows : Finset ℕ}

theorem reduce_support {b c : Fin J → ℚ}
    (h : ∀ r ∈ rows, (T.z r:ℚ) = ∑ j ∈ s, b j * T.u r j)
    (g : ∀ r ∈ rows, (T.z r:ℚ) = ∑ j ∈ s, c j * T.u r j)
    {i : Fin J} (hi : i ∈ s) (hd : b i ≠ c i) :
    T.Spans (s.erase i) rows := by
  let p := b i / (b i - c i)
  have he : (1-p)*b i+p*c i = 0 := by
    have hne := sub_ne_zero.mpr hd
    unfold p
    field_simp
    ring
  refine ⟨fun j => (1-p)*b j + p*c j,?_⟩
  intro r hr
  have hc : (∑ j ∈ s, ((1-p)*b j + p*c j) * T.u r j) = (T.z r:ℚ) := by
    simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, ← h r hr, ← g r hr]
    ring
  rw [← sum_erase_add _ _ hi, he, zero_mul, add_zero] at hc
  exact hc.symm

def gap (J : ℕ) := overhead J + 5

/-- On a narrow set of rows a large distance below an anchor row, the
original representation cannot be the only one. The new representation
would be too small at the anchor. This argument needs no lower bound for
a nonzero determinant. -/
theorem drop_column {anchor : ℕ}
    (hw : 0 < w) (hk : K ≤ w) (hj : J ≤ w)
    (good : ∀ r ∈ rows, T.Good K L r)
    (top : T.Good K L anchor)
    (thin : T.Narrow w rows) (far : ∀ r ∈ rows, r + gap J*w ≤ anchor)
    (c : Fin J → ℚ)
    (g : ∀ r ∈ rows, (T.z r:ℚ) = ∑ j ∈ s, c j * T.u r j)
    (gtop : (T.z anchor:ℚ) = ∑ j ∈ s, c j * T.u anchor j)
    (ne : rows.Nonempty) :
    ∃ i ∈ s, T.Spans (s.erase i) rows := by
  let X := anchor - gap J*w + K
  have hz : ∀ r ∈ rows, |(T.z r:ℚ)| ≤ 2^X := by
    intro r hr
    exact (good r hr).2.2.1.trans (two_mono (by unfold X; have := far r hr; omega))
  have span : T.Spans s rows := ⟨c,g⟩
  obtain ⟨b,hb,small⟩ := shorten hw hk hj good hz thin (Nat.lt_succ_self _)
    (span.modSpan 0 _)
  suffices ∃ i ∈ s, b i ≠ c i by
    obtain ⟨i,hi,h⟩ := this
    exact ⟨i,hi,reduce_support hb g hi h⟩
  by_contra! same
  have hcard : s.card ≤ J := by simpa using s.card_le_univ
  have hc := (two_self s.card).trans (two_mono hcard)
  have bd : |(T.z anchor:ℚ)| ≤ 2^(J+((X+overhead J*w)+(K+K))) := by
    rw [gtop]
    exact dot_bound s hc (fun j hj' => by rw [← same j hj']; exact small j hj')
      (fun j _ => top.bound j)
  obtain ⟨r,hr⟩ := ne
  have hgap := far r hr
  have lt : J+((X+overhead J*w)+(K+K)) < anchor := by
    unfold X gap at *
    rw [Nat.add_mul] at hgap ⊢
    omega
  exact (two_strict lt).not_ge (top.2.1.trans bd)

/-- The number of exponent cells at resolution D. -/
def cells (J K D : ℕ) := ((K*D+1)*(K*D+1))^J

def digit (K D w n : ℕ) : Fin (K*D+1) := ⟨n/w % (K*D+1),Nat.mod_lt _ (by omega)⟩

theorem digit_bounds {n : ℕ} (hw : 0 < w) (hL : L ≤ w*D) (hn : n ≤ K*L) :
    w*(digit K D w n).val ≤ n ∧ n ≤ w*(digit K D w n).val + w := by
  have hx : n / w ≤ K*D :=
    Nat.div_le_of_le_mul (hn.trans ((Nat.mul_le_mul_left K hL).trans_eq (by ring)))
  simp only [digit, Nat.mod_eq_of_lt (show n/w < K*D+1 by omega)]
  exact ⟨Nat.mul_div_le _ _,by simpa [Nat.mul_add] using (Nat.lt_mul_div_succ n hw).le⟩

/-- Checking a weighted cardinality bound separately in every cell. -/
theorem by_cells (hw : 0 < w) (hL : L ≤ w*D)
    (good : ∀ r ∈ rows, T.Good K L r)
    (check : ∀ q ⊆ rows, T.Narrow w q → (A*cells J K D)*q.card ≤ L) :
    A*rows.card ≤ L := by
  let C := Fin J → Fin (K*D+1) × Fin (K*D+1)
  let f : ℕ → C := fun r j => (digit K D w (T.a r j),digit K D w (T.b r j))
  let q := fun p => rows.filter (fun r => f r = p)
  have hs : ∀ p : C, T.Narrow w (q p) := by
    intro p
    refine ⟨fun j => w*(p j).1.val+w,fun j => w*(p j).2.val,?_⟩
    intro r hr j
    obtain ⟨hr',rfl⟩ := mem_filter.mp hr
    obtain ⟨_,ha,hb,_⟩ := (good r hr').2.2.2 j
    have h := digit_bounds hw hL ha
    exact ⟨h.2,Nat.add_le_add_right h.1 _,digit_bounds hw hL hb⟩
  have cs : Fintype.card C = cells J K D := by
    simp only [C,cells,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod]
  have sum : ∑ p : C, (q p).card = rows.card := by
    simpa [q] using sum_fiberwise rows f (fun _ => (1:ℕ))
  have bound := sum_le_card_nsmul (univ : Finset C) (fun p => A*cells J K D*(q p).card)
    L (fun p _ => check (q p) (filter_subset ..) (hs p))
  rw [← mul_sum,sum,card_univ,cs,smul_eq_mul,Nat.mul_comm A,Nat.mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_left bound (by unfold cells; positivity)

end Bounds.Compression
