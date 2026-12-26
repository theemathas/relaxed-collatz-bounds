import Bounds.LadderShift
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole

/-!
# A forbidden configuration on geometric samples

A pigeonhole argument yields an integer polynomial supported at the
good positions and vanishing to high order at 1. The initial moment
bound and sliding estimate propagate smallness from low to high
moments. The final nonzero coefficient precludes this propagation.
-/

namespace Bounds.Ladder
open Finset

private def digit {s : Finset ℕ} {P : ℕ} (v : s → Fin (2^P)) (i : ℕ) : ℕ :=
  if h : i ∈ s then (v ⟨i,h⟩).val else 0

private theorem digit_lt {s : Finset ℕ} {P : ℕ} (v : s → Fin (2^P)) (i : ℕ) :
    digit v i < 2^P := by
  unfold digit
  split
  · exact Fin.isLt _
  · exact Nat.pow_pos (by decide)

private theorem tab_lt {s : Finset ℕ} {P n : ℕ} (hs : s ⊆ range n)
    (v : s → Fin (2^P)) (j : ℕ) :
    (∑ i ∈ s, digit v i * i.choose j) < 2^(P+2*n) := by
  have hc : s.card < 2^n := by
    apply lt_of_le_of_lt (card_le_card hs)
    rw [card_range]
    exact n.lt_two_pow_self
  calc
    _ ≤ ∑ _i ∈ s, 2^P * 2^n := by
      apply sum_le_sum
      exact fun i hi => Nat.mul_le_mul (digit_lt v i).le
        ((Nat.choose_le_two_pow i _).trans
          (Nat.pow_le_pow_right (by decide : 0 < 2) (mem_range.mp (hs hi)).le))
    _ = s.card * (2^P * 2^n) := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    _ < 2^n * (2^P * 2^n) := Nat.mul_lt_mul_of_pos_right hc (by positivity)
    _ = _ := by rw [← pow_add, ← pow_add, show n+(P+n)=P+2*n by omega]

/-- A nonzero integer list of height 2^P whose first m moments vanish. -/
theorem polynomial {s : Finset ℕ} {n m P : ℕ} (hs : s ⊆ range n)
    (hsize : (P+2*n)*m < P*s.card) :
    ∃ p : ℕ → ℤ, (∃ i ∈ s, p i ≠ 0) ∧
      (∀ i ∈ s, |(p i:ℚ)| ≤ 2^P) ∧
      ∀ j, j < m → moment s (fun i => (p i:ℚ)) j = 0 := by
  let tab (v : s → Fin (2^P)) (j : Fin m) : Fin (2^(P+2*n)) :=
    ⟨_,tab_lt hs v j⟩
  have hc : Fintype.card (Fin m → Fin (2^(P+2*n))) < Fintype.card (s → Fin (2^P)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) hsize
  obtain ⟨v,w,hvw,htab⟩ := Fintype.exists_ne_map_eq_of_card_lt tab hc
  refine ⟨fun i => (digit v i:ℤ) - (digit w i:ℤ), ?_, ?_, ?_⟩
  · by_contra! h
    apply hvw
    funext i
    apply Fin.ext
    have := sub_eq_zero.mp (h i i.property)
    simpa [digit, i.property] using this
  · intro i _
    have hv : (digit v i:ℚ) < 2^P := by exact_mod_cast digit_lt v i
    have hw : (digit w i:ℚ) < 2^P := by exact_mod_cast digit_lt w i
    push_cast
    rw [abs_le]
    constructor <;> linarith [show (0:ℚ) ≤ digit v i by positivity,
      show (0:ℚ) ≤ digit w i by positivity]
  · intro j hj
    have h : (∑ i ∈ s, digit v i * i.choose j) = ∑ i ∈ s, digit w i * i.choose j :=
      congrArg Fin.val (congrFun htab ⟨j,hj⟩)
    unfold moment
    push_cast
    simp only [sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr (by exact_mod_cast h)

/-- A rational lies near a multiple of a fixed power of two. -/
def Near (G W : ℕ) (x : ℚ) : Prop :=
  ∃ z : ℤ, |x - 2^G * z| ≤ 2^W

private theorem near_tilt {s : Finset ℕ} {n P G W : ℕ} {p : ℕ → ℤ} {T r : ℚ}
    (hs : s ⊆ range n) (hp : ∀ i ∈ s, |(p i:ℚ)| ≤ 2^P)
    (hg : ∀ i ∈ s, Near G W (T * r^i)) (k : ℕ) :
    Near G (P+W+2*n) (tilted s (fun i => (p i:ℚ)) T r k) := by
  classical
  have h' : ∀ i, ∃ z : ℤ, i ∈ s → |T*r^i - 2^G*z| ≤ 2^W := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨z,hz⟩ := hg i hi
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h => False.elim (hi h)⟩
  choose z hz using h'
  refine ⟨∑ i ∈ s, p i * z i * i.choose k, ?_⟩
  unfold tilted moment
  push_cast
  rw [mul_sum, ← sum_sub_distrib,show P+W+2*n=n+((P+W)+n) by omega]
  apply exp_sum (card_bound hs)
  intro i hi
  convert exp_mul (exp_mul (hp i hi) (hz i hi)) (choose_bound (hs hi) k) using 2
  ring

private theorem cast_big {z : ℤ} (hz : z ≠ 0) : (1:ℚ) ≤ |(z:ℚ)| := by
  have h : 1 ≤ |z| := by have := abs_pos.mpr hz; omega
  exact_mod_cast h

private theorem round_small {x : ℚ} {G W A : ℕ}
    (h : Near G W x) (hW : W ≤ A) (hA : A+2 ≤ G)
    (hx : |x| ≤ 2^A) : |x| ≤ 2^W := by
  obtain ⟨z,hz⟩ := h
  by_cases h0 : z = 0
  · simpa [h0] using hz
  have h1 : (2:ℚ)^W ≤ 2^A := pow_le_pow_right₀ (by norm_num) hW
  have h2 : (2:ℚ)^(A+2) ≤ 2^G := pow_le_pow_right₀ (by norm_num) hA
  have h3 : (2:ℚ)^G ≤ |(2:ℚ)^G * z| := by
    rw [abs_mul,abs_of_pos (show 0 < (2:ℚ)^G by positivity)]
    exact le_mul_of_one_le_right (by positivity) (cast_big h0)
  have h4 : |(2:ℚ)^G * z| ≤ |x| + |x - (2:ℚ)^G*z| := by
    simpa only [sub_sub_cancel] using abs_sub x (x - (2:ℚ)^G*z)
  rw [pow_add] at h2
  exfalso
  linarith [show 0 < (2:ℚ)^A by positivity]

private theorem last_large {s : Finset ℕ} {n : ℕ} {p : ℕ → ℤ} {T r : ℚ}
    (hs : s ⊆ range n) (hp : ∃ i ∈ s, p i ≠ 0)
    (hT : 0 ≤ T) (hr : 1 ≤ r) :
    ∃ k < n, T ≤ |tilted s (fun i => (p i:ℚ)) T r k| := by
  let A := s.filter (fun i => p i ≠ 0)
  have hA : A.Nonempty := by
    obtain ⟨i,hi,hi'⟩ := hp
    exact ⟨i,mem_filter.mpr ⟨hi,hi'⟩⟩
  let k := A.max' hA
  have hk : k ∈ A := max'_mem _ _
  obtain ⟨hks,hk0⟩ := mem_filter.mp hk
  refine ⟨k, mem_range.mp (hs hks), ?_⟩
  unfold tilted moment
  rw [sum_eq_single_of_mem k hks]
  · rw [Nat.choose_self,Nat.cast_one,mul_one,abs_mul,
      abs_of_nonneg (mul_nonneg hT (zero_le_one.trans (one_le_pow₀ hr)))]
    exact (le_mul_of_one_le_right hT (one_le_pow₀ hr)).trans
      (le_mul_of_one_le_left (by positivity) (cast_big hk0))
  · intro i hi hik
    by_cases h0 : p i = 0
    · simp [h0]
    have hle : i ≤ k := le_max' A i (mem_filter.mpr ⟨hi,h0⟩)
    simp [Nat.choose_eq_zero_of_lt (lt_of_le_of_ne hle hik)]

/-- A polynomial on the good positions violating the size versus
order tradeoff rules out simultaneous near-multiples. -/
theorem forbidden_of_polynomial {s : Finset ℕ} {n m e P G W h A : ℕ} {T r : ℚ}
    (hs : s ⊆ range n) (he : s.card ≤ m+e)
    (hpoly : ∃ p : ℕ → ℤ, (∃ i ∈ s, p i ≠ 0) ∧
      (∀ i ∈ s, |(p i:ℚ)| ≤ 2^P) ∧
      ∀ j, j < m → moment s (fun i => (p i:ℚ)) j = 0)
    (hg : ∀ i ∈ s, Near G W (T * r^i))
    (hr : 1 < r) (hr' : 2^h * (r-1) ≤ 1) (hl : 1 ≤ 2^(h+2) * ((r-1)/r))
    (hT : |T| ≤ 2^A) (hbig : 2^(P+W+2*n) < T)
    (hgap : (h+2)*e + A + P + 4*n ≤ h*m)
    (hwide : (h+2)*(e+1) + 7*n + (P+W+2*n) + 2 ≤ G) :
    False := by
  obtain ⟨p,hp0,hp,hm⟩ := hpoly
  have hT0 : 0 ≤ T := le_trans (by positivity) hbig.le
  have small : ∀ k < n, |tilted s (fun i => (p i:ℚ)) T r k| ≤ 2^(P+W+2*n) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkn
      by_cases hk : k ≤ e
      · exact (tilt_initial hs hm hp hT hr hr' hl hk hkn hgap).trans (one_le_pow₀ (by norm_num))
      have hu := tilt_next hs he hm hT0 hr hl (by omega : e < k) hkn
        (fun j hj => ih j hj (hj.trans hkn))
      rw [← pow_add] at hu
      exact round_small (near_tilt hs hp hg k) (by omega) hwide hu
  obtain ⟨k,hk,hle⟩ := last_large hs hp0 hT0 hr.le
  exact hbig.not_ge (hle.trans (small k hk))

/-- If the gap G is large compared to the coefficient and sample
errors and if there are more coefficient lists than moment lists,
there cannot be a dense set of near-multiples. -/
theorem forbidden {s : Finset ℕ} {n m e P G W h A : ℕ} {T r : ℚ}
    (hs : s ⊆ range n) (he : s.card ≤ m+e)
    (hsize : (P+2*n)*m < P*s.card)
    (hg : ∀ i ∈ s, Near G W (T * r^i))
    (hr : 1 < r) (hr' : 2^h * (r-1) ≤ 1) (hl : 1 ≤ 2^(h+2) * ((r-1)/r))
    (hT : |T| ≤ 2^A) (hbig : 2^(P+W+2*n) < T)
    (hgap : (h+2)*e + A + P + 4*n ≤ h*m)
    (hwide : (h+2)*(e+1) + 7*n + (P+W+2*n) + 2 ≤ G) :
    False := by
  exact forbidden_of_polynomial hs he (polynomial hs hsize) hg hr hr' hl hT hbig hgap hwide

end Bounds.Ladder
