import Bounds.EntropyProjection
import Bounds.EntropyRank

/-! Coefficientwise rounding permits exact integer projections. Translation
from those projections to the observed integer weights costs one bounded
integer residual, independently of the large scale. -/

namespace Bounds.Entropy
open Finset

variable {L M N P K j : ℕ} {U : Finset ℕ} {W : ℕ → ℤ} {T r : ℚ}

private lemma floor_error (x : ℚ) : |(⌊x⌋ : ℚ) - x| ≤ 1 := by
  rw [abs_sub_le_iff]
  constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

private lemma partial_error {a z : Fin N → ℤ} {I : Finset (Fin N)}
    {t : Fin N → ℚ} {E : ℚ} (ha : ∀ i, (a i).natAbs ≤ P)
    (hE : 0 ≤ E) (hz : ∀ i ∈ I, |(z i : ℚ) - t i| ≤ E) :
    |(partialSum z I a : ℚ) - ∑ i ∈ I, (a i : ℚ) * t i| ≤ N * (P * E) := by
  unfold partialSum
  push_cast
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ I, P * E := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sub, abs_mul, ← Int.cast_abs, ← Nat.cast_natAbs]
      exact mul_le_mul (by exact_mod_cast ha i) (hz _ hi) (abs_nonneg _) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hi : I.card ≤ N := by simpa using card_le_univ I
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)

def rounded (N P : ℕ) (T r : ℚ) (i : Fin N) : ℤ := ⌊T * P^4 * r^i.val⌋

theorem rounded_injective {a : Fin K → Fin N → ℤ} (hP : 2 * (N * P) < P^4)
    (hT : (2:ℚ)^L ≤ T)
    (ha : ∀ u i, (a u i).natAbs ≤ P)
    (hsep : ∀ u v, u ≠ v → 1 ≤ (2:ℚ)^L * |∑ i, ((a u i : ℚ) - a v i) * r^i.val|) :
    Function.Injective fun u => partialSum (rounded N P T r) univ (a u) := by
  let c := T * P^4
  let F (u : Fin K) := ∑ i, (a u i : ℚ) * (c * r^i.val)
  let z := rounded N P T r
  have hp (u : Fin K) : |(partialSum z univ (a u) : ℚ) - F u| ≤ N * (P:ℚ) := by
    simpa only [mul_one] using
      partial_error (I := univ) (z := z) (t := fun i => c * r^i.val)
        (ha u) zero_le_one (fun i _ => floor_error _)
  intro u v he
  change partialSum z univ (a u) = partialSum z univ (a v) at he
  by_contra hne
  have h₁ : |F u - F v| ≤ 2 * (N * (P:ℚ)) := by
    apply (abs_sub_le _ (partialSum z univ (a u) : ℚ) _).trans
    rw [abs_sub_comm (F u), he, two_mul]
    have h := hp u
    rw [he] at h
    exact add_le_add h (hp v)
  have h₂ : F u - F v = c * ∑ i, ((a u i : ℚ) - a v i) * r^i.val := by
    unfold F
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have h₃ : 1 ≤ T * |∑ i, ((a u i : ℚ) - a v i) * r^i.val| :=
    (hsep u v hne).trans (mul_le_mul_of_nonneg_right hT (abs_nonneg _))
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show (0 : ℚ) ≤ P ^ 4 by positivity)
  have hT' : 0 < T := (by positivity : (0:ℚ) < 2^L).trans_le hT
  have hc : 0 ≤ c := by unfold c; positivity
  rw [h₂, abs_mul, abs_of_nonneg hc] at h₁
  unfold c at h₁
  have hP' : 2 * (N * (P : ℚ)) < P^4 := by exact_mod_cast hP
  linarith

def shifted (j : ℕ) (a : Fin N → ℤ) (m : ℕ) : ℤ :=
  if h : j ≤ m ∧ m - j < N then a ⟨m-j, h.2⟩ else 0

theorem shifted_bound {a : Fin N → ℤ} (ha : ∀ i, (a i).natAbs ≤ P) (m : ℕ) :
    (shifted j a m).natAbs ≤ P := by
  unfold shifted
  split
  · exact ha _
  · simp

private lemma measure_shifted (U : Finset ℕ) (W : ℕ → ℤ) (a : Fin N → ℤ) (j : ℕ) :
    measure U W (shifted j a) = ∑ i ∈ kept N U j, a i * W (i.val+j) := by
  let I := U.filter fun m => j ≤ m ∧ m-j < N
  have h : measure U W (shifted j a) = ∑ m ∈ I, shifted j a m * W m := by
    symm
    apply sum_subset (filter_subset _ _)
    intro m hm hm'
    have hn : ¬(j ≤ m ∧ m-j < N) := fun h => hm' (mem_filter.mpr ⟨hm, h⟩)
    simp [shifted, hn]
  rw [h]
  symm
  apply sum_bij (fun i _ => i.val + j)
  · intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).2, by omega⟩
  · intro i _ k _ he
    exact Fin.ext (Nat.add_right_cancel he)
  · intro m hm
    obtain ⟨hU, h₀, h₁⟩ := mem_filter.mp hm
    exact ⟨⟨m-j,h₁⟩, mem_filter.mpr ⟨mem_univ _, by simpa [Nat.sub_add_cancel h₀]⟩,
      Nat.sub_add_cancel h₀⟩
  · intro i _
    simp [shifted, i.isLt]

private lemma translate_error {a : Fin N → ℤ}
    (ha : ∀ i, (a i).natAbs ≤ P) (hr : 1 ≤ r)
    (hw : ∀ m ∈ U, |(W m:ℚ) - T * r^m| * (P:ℚ)^4 ≤ 1) (j : ℕ) :
    |(partialSum (rounded N P T r) (kept N U j) a : ℚ) -
      ((P:ℚ)^4 / r^j) * measure U W (shifted j a)| ≤ N * (P * (2:ℚ)) := by
  let c := (P:ℚ)^4 / r^j
  have hj : 1 ≤ r^j := one_le_pow₀ hr
  have hj' : 0 < r^j := zero_lt_one.trans_le hj
  have hc : 0 ≤ c := div_nonneg (by positivity) hj'.le
  have hc' : c ≤ (P:ℚ)^4 := div_le_self (by positivity) hj
  let t (i : Fin N) := c * W (i.val+j)
  have he (i : Fin N) (hi : i ∈ kept N U j) :
      |(rounded N P T r i : ℚ) - t i| ≤ 2 := by
    let m := i.val+j
    have hm : m ∈ U := (mem_filter.mp hi).2
    apply (abs_sub_le _ (T*P^4*r^i.val) _).trans
    rw [show (2:ℚ) = 1 + 1 by norm_num]
    refine add_le_add (floor_error _) ?_
    have hid : T * (P:ℚ)^4 * r^i.val = c * (T * r^m) := by
      unfold c m
      rw [pow_add]
      field_simp
    change |T * (P:ℚ)^4 * r^i.val - c * W m| ≤ 1
    rw [hid, ← mul_sub, abs_mul, abs_of_nonneg hc, abs_sub_comm, mul_comm]
    exact (mul_le_mul_of_nonneg_left hc' (abs_nonneg _)).trans (hw m hm)
  have h := partial_error ha (by norm_num : (0:ℚ) ≤ 2) he
  rw [measure_shifted]
  push_cast
  rw [mul_sum]
  convert h using 3
  exact sum_congr rfl fun _ _ => by unfold t c; ring

/-- If integer observations differ after real scaling by a bounded
amount, at most the length of one residual interval is lost in size. -/
private lemma residual {α : Type} [Fintype α] (f g : α → ℤ) {c : ℚ} {D : ℕ}
    (h : ∀ a, |(f a:ℚ) - c * g a| ≤ D) :
    (univ.image f).card ≤ (univ.image g).card * (2 * (D+1) + 1) := by
  let I := Icc (-((D+1 : ℕ) : ℤ)) ((D+1 : ℕ) : ℤ)
  let A := (univ.image g) ×ˢ I
  let t (x : ℤ × ℤ) := ⌊c * x.1⌋ + x.2
  have hs : univ.image f ⊆ A.image t := by
    apply image_subset_iff.mpr
    intro a _
    refine mem_image.mpr ⟨(g a, f a - ⌊c * g a⌋), mem_product.mpr
      ⟨mem_image_of_mem _ (mem_univ _), ?_⟩, by simp [t]⟩
    have hb : |(f a:ℚ) - ⌊c * g a⌋| ≤ D + (1:ℚ) := by
      apply (abs_sub_le _ (c * g a) _).trans
      rw [abs_sub_comm (c * g a)]
      exact add_le_add (h a) (floor_error _)
    change f a - ⌊c * g a⌋ ∈ Icc (-((D+1 : ℕ) : ℤ)) ((D+1 : ℕ) : ℤ)
    rw [mem_Icc, ← abs_le]
    exact_mod_cast hb
  have hc : I.card = 2 * (D+1) + 1 := by
    unfold I
    rw [Int.card_Icc]
    omega
  exact (card_le_card hs).trans (card_image_le.trans (by rw [show A = _ from rfl,
    card_product, hc]))

theorem translated_card {a : Fin K → Fin N → ℤ}
    (ha : ∀ u i, (a u i).natAbs ≤ P) (hr : 1 ≤ r)
    (hw : ∀ m ∈ U, |(W m:ℚ) - T * r^m| * (P:ℚ)^4 ≤ 1) (j : ℕ) :
    (univ.image fun u => partialSum (rounded N P T r) (kept N U j) (a u)).card ≤
    (univ.image fun u => measure U W (shifted j (a u))).card * (2 * (N * (P * 2) + 1) + 1) := by
  apply residual _ _ (c := (P:ℚ)^4 / r^j)
  intro u
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using translate_error (ha u) hr hw j

end Bounds.Entropy
