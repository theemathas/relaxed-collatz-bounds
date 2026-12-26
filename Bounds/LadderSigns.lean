import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Variation under a Pascal shift

A polynomial supported at d integer frequencies with a zero of order m
at 1 has at most d - m - 1 sign changes among its nonzero coefficients
when expanded at 1. We use Horner evaluation to track sign changes and
initial zeros together. The construction at the end gives a small set
of cuts that corrects all the signs at once.
-/

namespace Bounds.Ladder
open Finset

/-- An alternating subsequence of nonzero coefficients at or after i,
starting with the sign prescribed by b. -/
def Alt (f : ℕ → ℚ) (i : ℕ) (b : ℚ) : ℕ → Prop
  | 0 => True
  | k + 1 => ∃ j, i ≤ j ∧ 0 < b * f j ∧ Alt f (j+1) (-b) k

private theorem Alt.advance {f : ℕ → ℚ} {i k : ℕ} {b : ℚ}
    (h : Alt f i b k) (hs : b * f i ≤ 0) : Alt f (i+1) b k := by
  cases k with
  | zero => trivial
  | succ k =>
    obtain ⟨j,hj,hf,ht⟩ := h
    exact ⟨j, lt_of_le_of_ne hj (by rintro rfl; exact (not_lt.mpr hs) hf), hf, ht⟩

private theorem Alt.earlier {f : ℕ → ℚ} {i j k : ℕ} {b : ℚ}
    (h : Alt f j b k) (hi : i ≤ j) : Alt f i b k := by
  cases k with
  | zero => trivial
  | succ k =>
    obtain ⟨t,ht,hf,hs⟩ := h
    exact ⟨t,hi.trans ht,hf,hs⟩

private theorem alt_lift {f g : ℕ → ℚ}
    (h : ∀ i, g (i+1) = f i + f (i+1)) {i k : ℕ} {b : ℚ}
    (h0 : i = 0 → g 0 = f 0) (hg : Alt g i b k) :
    Alt f (i-1) b k := by
  induction k generalizing i b with
  | zero => trivial
  | succ k ih =>
    obtain ⟨j,hj,hg,ht⟩ := hg
    have tail : Alt f j (-b) k := by
      simpa only [Nat.add_sub_cancel] using ih (i := j+1) (by omega) ht
    by_cases hp : 0 < b * f j
    · exact ⟨j, by omega, hp, tail.advance (by rw [neg_mul]; linarith)⟩
    cases j with
    | zero =>
      rw [h0 (by omega)] at hg
      contradiction
    | succ j =>
      rw [h, mul_add] at hg
      exact ⟨j,by omega,by linarith,tail⟩

/-- Initial zeros of an updated row after cancellation of its constant
term consume alternating signs in the previous row. -/
private theorem alt_prepend {f : ℕ → ℚ}
    (hf : f 0 ≠ 0) {m k : ℕ} {b : ℚ}
    (hc : ∀ i, i < m → f i + f (i+1) = 0)
    (hb : b ≠ 0) (ha : Alt f m b k) :
    ∃ a, Alt f 0 a (m+k) := by
  have hn : ∀ i, i ≤ m → f i ≠ 0 := by
    intro i
    induction i with
    | zero => exact fun _ => hf
    | succ i ih =>
      intro hi hz
      apply ih (by omega)
      simpa [hz] using hc i hi
  induction m generalizing k b with
  | zero => exact ⟨b, by simpa using ha⟩
  | succ m ih =>
    have ht : Alt f m (-b) (k+1) := by
      by_cases hp : 0 < -b * f m
      · exact ⟨m,le_rfl,hp,by simpa using ha⟩
      have hneg := lt_of_le_of_ne (le_of_not_gt hp) (mul_ne_zero (neg_ne_zero.mpr hb) (hn m (by omega)))
      have hm : f (m+1) = -f m := by linarith [hc m (by omega)]
      have hp' : 0 < -b * f (m+1) := by rw [hm, mul_neg]; linarith
      refine ⟨m+1,by omega,hp',?_⟩
      rw [neg_neg]
      exact ha.advance (by rw [neg_mul] at hp'; linarith)
    simpa only [Nat.succ_add, Nat.add_succ] using
      ih (fun i hi => hc i (by omega)) (neg_ne_zero.mpr hb) ht (fun i hi => hn i (by omega))

/-- Variation budget after dropping initial zero terms. -/
private def Budget (f : ℕ → ℚ) (d : ℕ) : Prop :=
  ∀ (m k : ℕ) (b : ℚ), (∀ i, i < m → f i = 0) →
    Alt f m b (k+1) → m + (k+1) ≤ d

private theorem next_budget {f g : ℕ → ℚ} {d e : ℕ}
    (h : ∀ i, g (i+1) = f i + f (i+1))
    (h₀ : g 0 ≠ f 0 → d < e) (he : d ≤ e) (hf : Budget f d) :
    Budget g e := by
  intro m k b hz ha
  cases m with
  | zero =>
    by_cases hgf : g 0 = f 0
    · exact (hf 0 k b (by intro i hi; omega) (alt_lift h (fun _ => hgf) ha)).trans he
    cases k with
    | zero => exact Nat.le_trans (by simp) (Nat.succ_le_of_lt (h₀ hgf))
    | succ k =>
      obtain ⟨j,_,_,ht⟩ := ha
      have hl : Alt f j (-b) (k+1) := by
        simpa only [Nat.add_sub_cancel] using alt_lift h (by omega) ht
      have hle := hf 0 k (-b) (by intro i hi; omega) (hl.earlier (Nat.zero_le _))
      have := h₀ hgf
      omega
  | succ m =>
    have hl : Alt f m b (k+1) := by
      simpa only [Nat.add_sub_cancel] using alt_lift h (by omega) ha
    have hc : ∀ i, i < m → f i + f (i+1) = 0 :=
      fun i hi => (h i).symm.trans (hz (i+1) (by omega))
    by_cases hf0 : f 0 = 0
    · have hz' : ∀ i, i < m+1 → f i = 0 := by
        intro i
        induction i with
        | zero => exact fun _ => hf0
        | succ i ih =>
          intro hi
          simpa [ih (by omega)] using hc i (by omega)
      exact (hf (m+1) k b hz' (hl.advance (by rw [hz' m (by omega),mul_zero]))).trans he
    have hb : b ≠ 0 := by
      obtain ⟨j,_,hp,_⟩ := hl
      rintro rfl
      simp at hp
    obtain ⟨a,ht⟩ := alt_prepend hf0 hc hb hl
    have hle := hf 0 (m+k) a (by intro i hi; omega) ht
    have := h₀ (by rw [hz 0 (by omega)]; exact Ne.symm hf0)
    omega

private def shifted (s : Finset ℕ) (p : ℕ → ℚ) (j i : ℕ) : ℚ :=
  ∑ u ∈ s, p u * ((u-j).choose i : ℚ)

private theorem budget_shifted {n j : ℕ} {s : Finset ℕ} (p : ℕ → ℚ)
    (hs : ∀ i ∈ s, j ≤ i ∧ i < j+n) : Budget (shifted s p j) s.card := by
  induction n generalizing j s with
  | zero =>
    have h₀ : s = ∅ := by
      ext i
      exact iff_of_false (fun hi => by have := hs i hi; omega) (notMem_empty i)
    intro m k b _ ha
    obtain ⟨t,_,hp,_⟩ := ha
    simp [h₀, shifted] at hp
  | succ n ih =>
    have hs' : ∀ i ∈ s.erase j, j+1 ≤ i ∧ i < j+1+n := by
      intro i hi
      obtain ⟨hne,hmem⟩ := mem_erase.mp hi
      have := hs i hmem
      omega
    apply next_budget _ _ (card_le_card (erase_subset j s)) (ih (s := s.erase j) hs')
    · intro i
      unfold shifted
      have he : (∑ u ∈ s, p u * ((u-j).choose (i+1) : ℚ)) =
          ∑ u ∈ s.erase j, p u * ((u-j).choose (i+1) : ℚ) := by
        by_cases h : j ∈ s
        · rw [sum_erase_eq_sub h]
          simp
        · rw [erase_eq_of_notMem h]
      rw [he, ← sum_add_distrib]
      refine sum_congr rfl (fun u hu => ?_)
      have := hs' u hu
      rw [show u-j = (u-(j+1))+1 by omega, Nat.choose_succ_succ, Nat.cast_add, mul_add]
    · intro h
      by_cases hj : j ∈ s
      · exact card_erase_lt_of_mem hj
      · exfalso
        apply h
        simp [shifted, erase_eq_of_notMem hj]

/-- A linear factor switching sign just before t. -/
def cut (t i : ℕ) : ℚ := 2*(t:ℚ) - (2*(i:ℚ)+1)

def weight (S : Finset ℕ) (i : ℕ) : ℚ := ∏ t ∈ S, cut t i

theorem cut_pos {t i : ℕ} (h : i < t) : 1 ≤ cut t i := by
  unfold cut
  have ht : (i:ℚ)+1 ≤ t := by exact_mod_cast h
  linarith

theorem cut_neg {t i : ℕ} (h : t ≤ i) : cut t i ≤ -1 := by
  unfold cut
  have ht : (t:ℚ) ≤ i := by exact_mod_cast h
  linarith

theorem weight_insert {S : Finset ℕ} {t : ℕ} (ht : t ∉ S) (i : ℕ) :
    weight (insert t S) i = cut t i * weight S i := prod_insert ht

private theorem cuts {f : ℕ → ℚ} {n k i : ℕ} {b : ℚ}
    (ha : ¬Alt f i (-b) (k+1)) :
    ∃ S : Finset ℕ, S.card ≤ k ∧ (∀ t ∈ S, i ≤ t ∧ t < n) ∧
      ∀ j, i ≤ j → j < n → 0 ≤ b * f j * weight S j := by
  classical
  induction k generalizing b i with
  | zero =>
    refine ⟨∅, by simp, by simp, ?_⟩
    intro j hij _
    simp only [weight,prod_empty,mul_one]
    by_contra! h
    exact ha ⟨j,hij,by rw [neg_mul]; linarith, trivial⟩
  | succ k ih =>
    by_cases h : ∃ j, i ≤ j ∧ j < n ∧ b * f j < 0
    · let t := Nat.find h
      obtain ⟨hti,htn,htf⟩ : i ≤ t ∧ t < n ∧ b * f t < 0 := Nat.find_spec h
      have ht : ¬Alt f (t+1) (- -b) (k+1) :=
        fun htail => ha ⟨t,hti,by rw [neg_mul]; linarith,htail⟩
      obtain ⟨S,hc,hS,hW⟩ := ih ht
      have hts : t ∉ S := fun hmem => by have := hS t hmem; omega
      refine ⟨insert t S, by rw [card_insert_of_notMem hts]; omega, ?_, ?_⟩
      · intro u hu
        rcases mem_insert.mp hu with rfl|hm
        · exact ⟨hti,htn⟩
        · have := hS u hm
          omega
      intro j hij hjn
      rw [weight_insert hts]
      have hpre (hj : j ≤ t) : 0 ≤ weight S j := by
        apply prod_nonneg
        intro u hu
        have := hS u hu
        exact zero_le_one.trans (cut_pos (by omega))
      rcases lt_trichotomy j t with hlt|rfl|hgt
      · have hbf : 0 ≤ b * f j :=
          le_of_not_gt (fun hneg => Nat.find_min h hlt ⟨hij,hjn,hneg⟩)
        exact mul_nonneg hbf (mul_nonneg (zero_le_one.trans (cut_pos hlt)) (hpre hlt.le))
      · have hcut := cut_neg (le_refl t)
        exact mul_nonneg_of_nonpos_of_nonpos htf.le
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hpre le_rfl))
      · rw [show b * f j * (cut t j * weight S j) =
            (-b * f j * weight S j) * -cut t j by ring]
        exact mul_nonneg (hW _ hgt hjn) (neg_nonneg.mpr (by linarith [cut_neg hgt.le]))
    · refine ⟨∅, by simp, by simp, ?_⟩
      intro j hij hjn
      simp only [weight,prod_empty,mul_one]
      exact le_of_not_gt (fun hneg => h ⟨j,hij,hjn,hneg⟩)

/-- Binomial moments of a finitely supported list. -/
def moment (s : Finset ℕ) (p : ℕ → ℚ) (j : ℕ) : ℚ :=
  ∑ u ∈ s, p u * (u.choose j : ℚ)

/-- If m leading moments vanish, a product of at most card s - m
linear factors makes all moments nonnegative up to degree n - 1. -/
theorem moment_cuts {s : Finset ℕ} {n m e : ℕ} {p : ℕ → ℚ}
    (hs : s ⊆ range n) (he : s.card ≤ m+e)
    (hm : ∀ j, j < m → moment s p j = 0) :
    ∃ S : Finset ℕ, S ⊆ range n ∧ S.card ≤ e ∧
      ∀ j ∈ range n, 0 ≤ moment s p j * weight S j := by
  have hb : Budget (moment s p) s.card := by
    simpa only [moment,shifted,Nat.sub_zero] using
      budget_shifted (n := n) (j := 0) (s := s) p
        (fun i hi => ⟨Nat.zero_le _,by simpa using mem_range.mp (hs hi)⟩)
  have h : ¬Alt (moment s p) m (-1) (e+1) :=
    fun ha => by have := hb m e (-1) hm ha; omega
  obtain ⟨S,hc,hS,hW⟩ := cuts (n := n) (b := 1) h
  refine ⟨S, fun j hj => mem_range.mpr (hS j hj).2,hc,?_⟩
  intro j hj
  by_cases hlt : j < m
  · simp [hm j hlt]
  · simpa using hW j (by omega) (mem_range.mp hj)

/-- On an interval of length e we need at most e factors, regardless
of what the initial coefficients were. -/
theorem interval_cuts {x : ℕ → ℚ} {n m e : ℕ}
    (h₁ : ∀ i, i < m → x i = 0)
    (h₂ : ∀ i, m+e ≤ i → x i = 0) :
    ∃ S : Finset ℕ, S ⊆ range n ∧ S.card ≤ e ∧
      ∀ i ∈ range n, 0 ≤ x i * weight S i := by
  have aux (i k : ℕ) (b : ℚ) (ha : Alt x i b (k+1)) : i + k < m+e := by
    induction k generalizing i b with
    | zero =>
      obtain ⟨j,hj,hx,_⟩ := ha
      by_contra! h
      rw [h₂ j (by omega), mul_zero] at hx
      exact (lt_irrefl _) hx
    | succ k ih =>
      obtain ⟨j,hj,_,ht⟩ := ha
      have := ih _ _ ht
      omega
  have h : ¬Alt x m (-1) (e+1) := fun ha => (lt_irrefl _) (aux _ _ _ ha)
  obtain ⟨S,hc,hS,hW⟩ := cuts (n := n) (b := 1) h
  refine ⟨S, fun j hj => mem_range.mpr (hS j hj).2,hc,?_⟩
  intro j hj
  by_cases hlt : j < m
  · simp [h₁ j hlt]
  · simpa using hW j (by omega) (mem_range.mp hj)

end Bounds.Ladder
