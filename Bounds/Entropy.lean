import Bounds.EntropyRounding

/-! Rank compression for dense observations of a geometric progression.
The proof combines exact projection bounds for integer digit sums with
the rank expansion and elementary rounding estimates. No equidistribution
of the set of observed positions is assumed. -/

namespace Bounds.Entropy
open Finset Module

variable {L M N P G s C A : ℕ} {U : Finset ℕ} {W : ℕ → ℤ} {T r : ℚ}

private lemma digit_size (hP : 8 ≤ P) (hC : C ≤ P) : 2 * (C * P) < P^4 := by
  have hp : 0 < P := by omega
  calc
    _ ≤ 2 * (P * P) := by gcongr
    _ < P * (P * P) := by gcongr; omega
    _ = P ^ 3 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hp (by decide)

private lemma residual_size (hP : 8 ≤ P) (hN : N ≤ P) :
    2 * (N * (P * 2) + 1) + 1 ≤ P^4 := by
  have hp : 0 < P := by omega
  calc
    _ ≤ 2 * (P * (P * 2) + 1) + 1 := by gcongr
    _ ≤ 8 * (P * P) := by nlinarith
    _ ≤ P * (P * P) := by gcongr
    _ = P^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hp (by decide)

private lemma digit_budget (hP : 8 ≤ P) (hC : C ≤ P) :
    2 * (P + C * (P * P^4)) ≤ P^10 := by
  have hp : 0 < P := by omega
  have hle : P ≤ P^6 := by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 6 by decide)
  calc
    _ ≤ 2 * (P^6 + P * (P * P^4)) := by gcongr
    _ = 4 * P^6 := by ring
    _ ≤ P * P^6 := by gcongr; omega
    _ = P^7 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hp (by decide)

private lemma sumset_budget (hA : 1 ≤ A) (hP : 8 ≤ P) (hC : C ≤ P) :
    2 * (C * ((P + C * (P * P^4)) * (A * P^4))) + 1 ≤ A * P^16 := by
  have hp : 0 < P := by omega
  have h₀ := digit_budget hP hC
  have h₁ : 1 ≤ A * P^15 := one_le_mul_of_one_le_of_one_le hA (Nat.one_le_pow _ _ hp)
  calc
    _ = C * ((2 * (P + C * (P * P^4))) * (A * P^4)) + 1 := by ring
    _ ≤ P * (P^10 * (A * P^4)) + 1 := by gcongr
    _ = A * P^15 + 1 := by ring
    _ ≤ 2 * (A * P^15) := by omega
    _ ≤ P * (A * P^15) := by gcongr; omega
    _ = _ := by ring

private lemma sample_size (hP : 8 ≤ P) (hM : M ≤ G) (he : P = 2^G)
    (hT : T ≤ (2:ℚ)^(L+1)) (ht : 0 ≤ T)
    (hr : 1 ≤ r) (hr' : r ≤ 3) (hu : U ⊆ range M)
    (hw : ∀ m ∈ U, |(W m:ℚ) - T * r^m| * (P:ℚ)^4 ≤ 1) (i : ℕ) (hi : i ∈ U) :
    (W i).natAbs ≤ 2^L * P^4 := by
  have hp : (8:ℚ) ≤ P := by exact_mod_cast hP
  have hp' : (1:ℚ) ≤ P := by linarith
  have hw' : |(W i:ℚ) - T * r^i| ≤ 1 :=
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hp')).trans (hw i hi)
  have hi' : i ≤ G := (mem_range.mp (hu hi)).le.trans hM
  have hr0 : 0 ≤ r := by linarith
  have hri : r^i ≤ (P:ℚ)^2 := by
    calc
      _ ≤ (4:ℚ)^G := by
        apply (pow_le_pow_right₀ hr hi').trans
        gcongr
        linarith
      _ = _ := by rw [he, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm G, pow_mul]; norm_num
  have hA : (1:ℚ) ≤ 2^L * (P:ℚ)^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hp')
  have hbound : |(W i : ℚ)| ≤ 2^L * (P:ℚ)^4 := by
    calc
      _ = |((W i:ℚ) - T * r^i) + T * r^i| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1 + 2^(L+1) * (P:ℚ)^2 := by
        rw [abs_of_nonneg (show 0 ≤ T * r^i by positivity)]
        gcongr
      _ ≤ 3 * (2^L * (P:ℚ)^2) := by rw [pow_succ]; linarith
      _ ≤ (P:ℚ)^2 * (2^L * (P:ℚ)^2) := by gcongr; nlinarith
      _ = _ := by ring
  rw [← Int.cast_abs, ← Nat.cast_natAbs] at hbound
  exact_mod_cast hbound

private lemma cardinal_bound (hP : 8 ≤ P) (hM : M ≤ G) (he : P = 2^G)
    (hN : N ≤ M) (hT : T ≤ (2:ℚ)^(L+1)) (ht : (2:ℚ)^L ≤ T)
    (hr : 1 ≤ r) (hr' : r ≤ 3) (hu : U ⊆ range M) (hm : 0 < M)
    (hw : ∀ m ∈ U, |(W m:ℚ) - T * r^m| * (P:ℚ)^4 ≤ 1)
    {a : Fin (2^L) → Fin N → ℤ} (ha : ∀ u i, (a u i).natAbs ≤ P)
    (hsep : ∀ u v, u ≠ v → 1 ≤ (2:ℚ)^L * |∑ i, ((a u i : ℚ) - a v i) * r^i.val|) :
    (2^L)^(U.card - N) * (P ^ finrank ℚ (S U W (10 * G))) ^ M ≤
      (2^L * P^20)^M := by
  have hMP : M ≤ P := by rw [he]; exact hM.trans Nat.lt_two_pow_self.le
  have hNP := hN.trans hMP
  have hUP : U.card ≤ P := (card_le_card hu).trans (by simpa using hMP)
  have hinj := rounded_injective (digit_size hP hNP) ht ha hsep
  obtain ⟨b, j, _, hb, hlow⟩ := projection (by positivity) ha hinj hu hm
  have hW := sample_size hP hM he hT ((by positivity : (0:ℚ) ≤ 2^L).trans ht) hr hr' hu hw
  have hG : 2 * (P + U.card * (P * P^4)) ≤ 2^(10 * G) := by
    exact (digit_budget hP hUP).trans (by rw [he, ← pow_mul, mul_comm G])
  have hg := measure_expansion (f := fun u => shifted j (b u))
    (fun u i _ => shifted_bound (hb u) i) hW (digit_size hP hUP) hG
  have hg' := hg.trans (sumset_budget (Nat.one_le_pow L 2 (by decide)) hP hUP)
  have hcard := translated_card hb hr hw j
  apply (Nat.mul_le_mul_right _ hlow).trans
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  apply (Nat.mul_le_mul_right _ hcard).trans
  rw [mul_right_comm]
  exact (Nat.mul_le_mul hg' (residual_size hP hNP)).trans (by rw [mul_assoc, ← pow_add])

private lemma exponents {q : ℕ} (hm : 0 < M) (hN : N * s ≤ M) (hU : s * (M-C) ≤ M)
    (hc : (2^L)^(C-N) * ((2^G)^q)^M ≤ (2^L * (2^G)^20)^M) :
    q * G * s ≤ 2 * L + 20 * G * s := by
  have h : L * (C-N) + G * q * M ≤ (L + G * 20) * M := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rwa [pow_add, pow_mul, pow_mul, pow_mul, pow_mul, pow_add, pow_mul]
  have h' : s * M ≤ s * (C-N) + 2 * M := by
    have hx : M ≤ (C-N) + N + (M-C) := by omega
    have hy := Nat.mul_le_mul_left s hx
    linarith
  apply Nat.le_of_mul_le_mul_right _ hm
  linarith only [Nat.mul_le_mul_left s h, Nat.mul_le_mul_left L h']

/-- Compression of the solution space on an arbitrary dense sample.
A full window gives `2^L` separated digit sums. The observation scale
has `L` bits and relative hole count is at most `1/s`. The rank is at
most `20 + 2L/(Gs)`, with no regularity assumption on the holes. -/
theorem compression (hG : 3 ≤ G) (hs : 0 < s) (hm : 0 < M)
    (hN : N * s ≤ M) (hM : M ≤ G) (hr : 1 ≤ r) (hr' : r ≤ 3)
    (ht : (2:ℚ)^L ≤ T) (hT : T ≤ (2:ℚ)^(L+1))
    (hu : U ⊆ range M) (hU : s * (M - U.card) ≤ M)
    (hw : ∀ i ∈ U, |(W i:ℚ) - T * r^i| * (2:ℚ)^(100 * G) ≤ 1)
    (hspread : ∃ a : Fin (2^L) → Fin N → ℤ, (∀ u i, (a u i).natAbs ≤ 2^G) ∧
      ∀ u v, u ≠ v → 1 ≤ (2:ℚ)^L * |∑ i, ((a u i : ℚ) - a v i) * r^i.val|) :
    finrank ℚ (S U W (10 * G)) * G * s ≤ 2 * L + 20 * G * s := by
  obtain ⟨a, ha, hsep⟩ := hspread
  have hP : 8 ≤ 2^G := Nat.pow_le_pow_right (n := 2) (by decide) hG
  have hNM : N ≤ M := (Nat.le_mul_of_pos_right N hs).trans hN
  have hw' (i : ℕ) (hi : i ∈ U) : |(W i:ℚ) - T * r^i| * ((2^G : ℕ):ℚ)^4 ≤ 1 := by
    apply le_trans _ (hw i hi)
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact exponents hm hN hU (cardinal_bound hP hM rfl hNM hT ht hr hr' hu hm hw' ha hsep)

end Bounds.Entropy
