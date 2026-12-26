import Bounds.LadderSieve

/-!
# Quantitative mean bound on the excess

With few run endpoints, the aggregate of excesses up to modulus
n/s^12 is small. The proof uses the elementary variance estimate
in the middle range and counts endpoints directly for small moduli.
-/

namespace Bounds.Ladder
open Finset

def cutoff (n s : ℕ) : ℕ := n / s^12 + 1

theorem cutoff_lower {n s : ℕ} (hs : 0 < s) :
    n < s^12 * cutoff n s := Nat.lt_mul_div_succ _ (by positivity)

theorem cutoff_upper {n s : ℕ} (hn : s^12 ≤ n) :
    s^12 * cutoff n s ≤ 2*n := by
  unfold cutoff
  rw [Nat.mul_succ]
  have := Nat.mul_div_le n (s^12)
  omega

private theorem excess_small (U : Finset ℕ) (a : ℕ) :
    (∑ p ∈ Ico 1 a, ∑ i ∈ U, excess U p i) ≤ a * U.card * (ends U).card := by
  calc
    _ ≤ ∑ _p ∈ Ico 1 a, ∑ _i ∈ U, (ends U).card :=
      sum_le_sum (fun _ hp => sum_le_sum (fun _ _ => excess_runs U (mem_Ico.mp hp).1 _))
    _ = (a-1) * U.card * (ends U).card := by
      simp only [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.card_Ico,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

private theorem young_total {E V H N S : ℚ}
    (hN : 0 < N) (hS : 1 ≤ S) (hV : S^12*V ≤ 20*N^2*S^2)
    (hH : H ≤ 2*N*S^2)
    (hE : 2*(N/S^6)*E ≤ 2*N*V + (N/S^6)^2*H) :
    S^4*E ≤ 21*N^2 := by
  have hs : 0 < S := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hV hN.le
  have h₂ := mul_le_mul_of_nonneg_left hH (sq_nonneg N)
  apply le_of_mul_le_mul_left _ (show 0 < 2*N*S^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hE (show 0 ≤ S^12 by positivity)
  have he : S^12 * (2 * (N/S^6) * E) = 2*N*S^6*E := by field_simp
  have he' : S^12 * ((N/S^6)^2*H) = N^2*H := by field_simp
  rw [he,mul_add,he'] at h₃
  linarith

private theorem variance_sum_bound {U : Finset ℕ} {a b n s : ℕ}
    (hU : U ⊆ range n) (ha : 0 < a) (hab : a ≤ b)
    (hs : 1 ≤ s) (hn : n ≤ 2^(s^2)) (hb : s^12*b ≤ 3*n)
    (ha' : s^12*(n/a)*(ends U).card ≤ n) :
    (s:ℚ)^12 * (∑ p ∈ Ico a b, variance U p) ≤ 20*n^2*(s:ℚ)^2 := by
  have hd : (U.card:ℚ) ≤ n := by
    exact_mod_cast (card_le_card hU).trans (card_range n).le
  have hh : harmonic 1 (n+1) ≤ 2*(s:ℚ)^2 := by
    have : (1:ℚ) ≤ (s:ℚ)^2 := one_le_pow₀ (by exact_mod_cast hs)
    refine (harmonic_le hn).trans ?_
    push_cast
    linarith
  have h₁ : (s:ℚ)^12 * b * U.card ≤ 3*n^2 := by
    rw [show (3:ℚ)*n^2 = 3*n*n by ring]
    exact mul_le_mul (by exact_mod_cast hb) hd (by positivity) (by positivity)
  have h₂ := mul_le_mul h₁ hh (harmonic_nonneg _ _) (by positivity)
  have h₃ : (s:ℚ)^12 * (↑(n/a):ℚ) * (ends U).card * U.card ≤ (n:ℚ)^2 := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast ha') hd (by positivity) (by positivity)
  have h₄ : (n:ℚ)^2 ≤ n^2*(s:ℚ)^2 :=
    le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by exact_mod_cast hs))
  refine (mul_le_mul_of_nonneg_left (sieve hU ha hab) (by positivity)).trans ?_
  linarith [sq_nonneg (n:ℚ)]

private theorem excess_middle {U : Finset ℕ} {a b n s : ℕ}
    (hU : U ⊆ range n) (ha : 0 < a) (hab : a ≤ b) (hbn : b ≤ n)
    (hs : 1 ≤ s) (hn : n ≤ 2^(s^2)) (hb : s^12*b ≤ 3*n)
    (ha' : s^12*(n/a)*(ends U).card ≤ n) :
    s^4 * (∑ p ∈ Ico a b, ∑ i ∈ U, excess U p i) ≤ 21*n^2 := by
  let C : ℚ := n/(s:ℚ)^6
  have hv := variance_sum_bound hU ha hab hs hn hb ha'
  have hh : (U.card:ℚ)*harmonic a b ≤ 2*n*(s:ℚ)^2 := by
    rw [show 2*(n:ℚ)*(s:ℚ)^2 = n*(2*(s:ℚ)^2) by ring]
    apply mul_le_mul _ _ (harmonic_nonneg _ _) (by positivity)
    · exact_mod_cast (card_le_card hU).trans (card_range n).le
    · refine (harmonic_mono ha (by omega : b ≤ n+1)).trans ((harmonic_le hn).trans ?_)
      have : (1:ℚ) ≤ (s:ℚ)^2 := one_le_pow₀ (by exact_mod_cast hs)
      push_cast
      linarith
  have h : 2*C * (∑ p ∈ Ico a b, ∑ i ∈ U, (excess U p i:ℚ)) ≤
      2*n * (∑ p ∈ Ico a b, variance U p) + C^2 * (U.card * harmonic a b) := by
    unfold harmonic
    rw [← mul_assoc (C^2), mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum (fun _ hp => variance_charge hU (ha.trans_le (mem_Ico.mp hp).1)
      ((mem_Ico.mp hp).2.le.trans hbn) C)
  have hn' : 0 < n := by omega
  exact_mod_cast young_total (by positivity) (by exact_mod_cast hs) hv hh h

/-- Total excess in valuations can be charged modulus by modulus. -/
theorem excess_sum {U : Finset ℕ} {n s : ℕ}
    (hU : U ⊆ range n) (hs : 22 ≤ s) (hn : n ≤ 2^(s^2))
    (hsize : ((ends U).card+1)^2 * s^24 ≤ n) :
    s^3 * (∑ p ∈ Ico 1 (cutoff n s+1), ∑ i ∈ U, excess U p i) ≤ n^2 := by
  let M := (ends U).card
  let a := (M+1)*s^12
  let b := cutoff n s + 1
  have hpos : 0 < s := by omega
  have hs12 : 3 ≤ s^12 := (by omega : 3 ≤ s).trans (Nat.le_self_pow (by decide) _)
  have ha : 0 < a := by unfold a; positivity
  have hsize' : a*a ≤ n := by
    rw [show a*a = (M+1)^2*s^24 by unfold a; ring]
    exact hsize
  have ha' : s^12 ≤ a := Nat.le_mul_of_pos_left _ (by omega)
  have hn' := ha'.trans ((Nat.le_mul_of_pos_left a ha).trans hsize')
  have hab : a ≤ b := by
    have h : a ≤ n/s^12 :=
      (Nat.le_div_iff_mul_le (by omega)).mpr ((Nat.mul_le_mul_left _ ha').trans hsize')
    unfold b cutoff
    omega
  have hb : s^12 * b ≤ 3*n := by
    have := cutoff_upper hn'
    unfold b
    rw [Nat.mul_succ]
    omega
  have hbn : b ≤ n := by
    have := (Nat.mul_le_mul_right b hs12).trans hb
    omega
  have hm : M * s^12 ≤ a := Nat.mul_le_mul_right _ (by omega)
  have ha'' : s^12*(n/a)*M ≤ n := by
    rw [show s^12*(n/a)*M = M*s^12*(n/a) by ring]
    exact (Nat.mul_le_mul_right _ hm).trans (Nat.mul_div_le _ _)
  have hsmall : s^4 * (∑ p ∈ Ico 1 a, ∑ i ∈ U, excess U p i) ≤ n^2 := by
    refine (Nat.mul_le_mul_left _ (excess_small U a)).trans ?_
    rw [show s^4 * (a*U.card*M) = a * (M*s^4) * U.card by ring, sq]
    exact Nat.mul_le_mul ((Nat.mul_le_mul_left a
      ((Nat.mul_le_mul_left M (Nat.pow_le_pow_right hpos (by decide : 4 ≤ 12))).trans hm)).trans
       hsize') ((card_le_card hU).trans (card_range _).le)
  have hmid := excess_middle hU ha hab hbn (by omega) hn hb ha''
  have ht : s^4 * (∑ p ∈ Ico 1 b, ∑ i ∈ U, excess U p i) ≤ 22*n^2 := by
    rw [← sum_Ico_consecutive _ ha hab, mul_add]
    exact (Nat.add_le_add hsmall hmid).trans (by omega)
  apply le_of_mul_le_mul_left _ hpos
  rw [← mul_assoc,← pow_succ']
  exact ht.trans (Nat.mul_le_mul_right _ hs)

end Bounds.Ladder
