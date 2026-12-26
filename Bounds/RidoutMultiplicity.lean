import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A rational root of order k forces the k-th power of its reduced
denominator to divide the top coefficient. Clear denominators and
reduce modulo this power. The surviving terms lie in a band of
width at most k. Translation by Pascal's recurrence isolates the top. -/

namespace Bounds.Ridout
open Finset

private lemma shift_band {D k : ℕ} {s : Finset (Fin (D+1))} {u : Fin (D+1) → ℤ} {q : ℤ}
    (hz : ∀ j < k, q ∣ ∑ a ∈ s, u a * (Nat.choose a.val j:ℤ)) :
    ∀ l, (∀ a ∈ s, l ≤ a.val) →
      ∀ j < k, q ∣ ∑ a ∈ s, u a * (Nat.choose (a.val-l) j:ℤ) := by
  intro l
  induction l with
  | zero => intro _; simpa only [Nat.sub_zero] using hz
  | succ l ih =>
    intro hl j hj
    induction j with
    | zero => simpa using hz 0 hj
    | succ j hj' =>
      apply (dvd_add_right (hj' (by omega))).mp
      rw [← sum_add_distrib]
      convert ih (fun a ha => Nat.le_of_succ_le (hl a ha)) _ hj using 2
      rename_i a ha
      have := hl a ha
      rw [← mul_add,← Int.natCast_add,← Nat.choose_succ_succ,
        show (a.val-l.succ).succ = a.val-l by omega]

theorem multiplicity {D k : ℕ} {x : ℚ} {c : Fin (D+1) → ℤ}
    (_hx : x ≠ 0) (hc : c ≠ 0)
    (h : ∀ j < k, (∑ a, (c a:ℚ) * Nat.choose a.val j * x^a.val) = 0) :
    ∃ a, x.den^k ≤ (c a).natAbs := by
  classical
  let t := univ.filter (fun a => c a ≠ 0)
  have ht : t.Nonempty := by
    by_contra ht
    apply hc
    funext a
    by_contra hn
    exact ht ⟨a,mem_filter.mpr ⟨mem_univ a,hn⟩⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image t Fin.val ht
  have hn := (mem_filter.mp hA).2
  refine ⟨A,Nat.le_of_dvd (Int.natAbs_pos.mpr hn) ?_⟩
  by_cases hk : k = 0
  · simp [hk]
  let u (a : Fin (D+1)) := c a * x.num^a.val * (x.den:ℤ)^(A.val-a.val)
  have h₀ (j : ℕ) (hj : j < k) :
      (∑ a ∈ t, u a * (Nat.choose a.val j:ℤ)) = 0 := by
    apply Int.cast_injective (α:=ℚ)
    rw [Int.cast_sum,Int.cast_zero,← mul_zero ((x.den:ℚ)^A.val),← h j hj,
      mul_sum,← sum_filter_of_ne (s:=univ) (p:=fun a => c a ≠ 0) (by
        intro a _ ha
        exact fun hz => ha (by simp [hz]))]
    refine sum_congr rfl fun a ha => ?_
    have hs := Nat.sub_add_cancel (hmax a ha)
    unfold u
    push_cast
    rw [← Rat.mul_den_eq_num,mul_pow]
    conv_rhs => rw [← hs,pow_add]
    ring
  let L := A.val+1-k
  let s := t.filter (fun a => L ≤ a.val)
  have h₁ (j : ℕ) (hj : j < k) :
      (x.den:ℤ)^k ∣ ∑ a ∈ s, u a * (Nat.choose a.val j:ℤ) := by
    have hd : (x.den:ℤ)^k ∣ ∑ a ∈ t \ s, u a * (Nat.choose a.val j:ℤ) := by
      apply dvd_sum
      intro a ha
      obtain ⟨hat,has⟩ := mem_sdiff.mp ha
      have hh : ¬ L ≤ a.val := fun h' => has (mem_filter.mpr ⟨hat,h'⟩)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by unfold L at hh; omega)) _) _
    rw [← dvd_add_right hd,sum_sdiff (filter_subset _ _),h₀ _ hj]
    exact dvd_zero _
  have hAs : A ∈ s := mem_filter.mpr ⟨hA,by unfold L; omega⟩
  have hd := shift_band h₁ L (fun a ha => (mem_filter.mp ha).2)
    (A.val-L) (by unfold L; omega)
  rw [sum_eq_single_of_mem A hAs (by
    intro a ha ha'
    have hle := hmax a (mem_filter.mp ha).1
    have hge : L ≤ a.val := (mem_filter.mp ha).2
    have hne : a.val ≠ A.val := fun he => ha' (Fin.ext he)
    rw [Nat.choose_eq_zero_of_lt (by omega),Int.natCast_zero,mul_zero]),
    Nat.choose_self,Int.natCast_one,mul_one] at hd
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  simp [u,Int.natAbs_mul,Int.natAbs_pow] at hd'
  exact (x.reduced.symm.pow_left k |>.pow_right A.val).dvd_of_dvd_mul_right hd'

#print axioms multiplicity

end Bounds.Ridout
