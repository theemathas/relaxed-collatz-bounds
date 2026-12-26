import Bounds.EntropyArchMoment

/-! Propagating vanishing of the integer moments one order at a time.
The Taylor estimate and the approximation errors are separately at most
one quarter after normalization, forcing exact vanishing. -/

noncomputable section
namespace Bounds.Entropy.Arch
open Finset Polynomial

variable {ι : Type} [Fintype ι] {c z : ι → ℤ} {n : ι → ℕ}
    {I b M m N L v S : ℕ} {u : ℝ}

private lemma tiny {r : ℝ} {e k : ℕ} (hr : 0 ≤ r)
    (hv : e+k ≤ v) (h : r * 2^v ≤ 2^e) : r * 2^k ≤ 1 := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^e)
  rw [one_mul,mul_assoc,←pow_add,add_comm k]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hv) hr).trans h

private lemma approx (h : Grid u b M) (hL : L + 4 ≤ M) (hN : I ≤ N)
    (hv : 50*M*N ≤ v)
    (hI : Fintype.card ι ≤ 2^(2*I)) (hc : ∀ i, (c i).natAbs ≤ 2^(8*M*I))
    (hn : ∀ i, n i ≤ I*2^(L+2))
    (hz : ∀ i, |(u^m)^(n i) - (z i:ℝ)^m| * 2^v ≤ 2^(6*M*I)) (s : ℕ) (hs : s ≤ N) :
    |(u^m/width b M)^s * (taylor (nodes u b M m) (aux (width b M) c n)).coeff s -
      (Padic.form c n z m s:ℝ)| * 2^(28*M*N) ≤ 1 := by
  refine tiny (abs_nonneg _) (le_trans ?_ hv) (discrepancy h hI hc hn hz s)
  have hm : 1 ≤ M := h.hm
  have h₀ : I ≤ M*N := by simpa using Nat.mul_le_mul hm hN
  nlinarith only [h₀,Nat.mul_le_mul_left M hN,Nat.mul_le_mul (show L+3 ≤ M by omega) hs]

private lemma small {r y : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y)
    (hi : 0 < I) (hs : 256*I ≤ S) (hl : L + 4 ≤ M)
    (hy' : y ≤ 2^L)
    (h : r * 2^(2*M*S) ≤ 16^S * (2 + 2^(2*I+(8*M*I+204*M*I)))) :
    y^S * r * 4 ≤ 1 := by
  let B := 2*I+(8*M*I+204*M*I)
  have he : 2 + (2:ℝ)^B ≤ 2^(B+1) := by
    have h₂ : (2:ℝ) ≤ 2^B := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ B by unfold B; omega)
    rw [pow_succ]
    linarith only [h₂]
  have hv : L*S + 4*S + (B+1) + 2 ≤ 2*M*S := by
    have hm : 1 ≤ M := by omega
    have h₀ : I ≤ M*I := by simpa using Nat.mul_le_mul_right I hm
    unfold B
    nlinarith only [h₀,hi,Nat.mul_le_mul_left M hs,Nat.mul_le_mul_right S hl]
  have ht : r * 2^(2*M*S) ≤ 2^(4*S+(B+1)) := by
    rw [pow_add,pow_mul (2:ℝ) 4,show (2:ℝ)^4 = 16 by norm_num]
    exact h.trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hd := tiny hr (show 4*S+(B+1)+(L*S+2) ≤ 2*M*S by omega) ht
  rw [pow_add,pow_mul (2:ℝ) L,show (2:ℝ)^2 = 4 by norm_num,←mul_assoc,mul_comm r] at hd
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hy' _) hr)
    (by norm_num : (0:ℝ) ≤ 4)).trans hd


private lemma integral {x : ℝ} {a : ℤ}
    (h : |x| * 4 ≤ 1) (h' : |x - (a:ℝ)| * 4 ≤ 1) : a = 0 := by
  have h₀ : |(a:ℝ)| < 1 := by
    have ht := abs_sub x (x - (a:ℝ))
    rw [sub_sub_cancel] at ht
    linarith only [ht,h,h']
  have h₁ : |a| < 1 := by exact_mod_cast h₀
  rw [abs_lt] at h₁
  omega

theorem propagate (h : Grid u b M) (hL : L + 4 ≤ M) (hb : b ≤ 2^L)
    (h₀ : 0 < I) (hs : 256*I ≤ S) (hs' : S ≤ N) (hv : 50*M*N ≤ v)
    (hI : Fintype.card ι ≤ 2^(2*I)) (hc : ∀ i, (c i).natAbs ≤ 2^(8*M*I))
    (hn : ∀ i, n i ≤ 3*b*I)
    (hz : ∀ m < M, ∀ i, |(u^m)^(n i) - (z i:ℝ)^m| * 2^v ≤ 2^(6*M*I))
    (hmom : ∀ m < M, ∀ s < S, Padic.form c n z m s = 0) (hm : m < M) :
    Padic.form c n z m S = 0 := by
  have hn' (i : ι) : n i ≤ I*2^(L+2) := by
    rw [pow_add]
    refine (hn i).trans ?_
    nlinarith only [Nat.mul_le_mul_left I hb]
  have hN : I ≤ N := by omega
  have hprec (i : ℕ) (hi : i < M) (s : ℕ) (ht : s < S) :
      |(taylor (nodes u b M i) (aux (width b M) c n)).coeff s| * 2^(28*M*S) ≤ 1 := by
    have hu := approx h hL hN hv hI hc hn' (hz i hi) s (ht.le.trans hs')
    rw [hmom i hi s ht,Int.cast_zero,sub_zero,abs_mul] at hu
    have hr := (h.ratio hi).1
    have hq : 1 ≤ |(u^i/width b M)^s| :=
      (one_le_pow₀ hr).trans (le_abs_self _)
    refine le_trans ?_ hu
    exact mul_le_mul (le_mul_of_one_le_left (abs_nonneg _) hq)
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hs'))
      (by positivity) (by positivity)
  have hh := h.spaced.extrapolate hm (by positivity) (coeff_bound h hm hI hc hn) hprec
  apply integral (x := (u^m / width b M)^S *
    (taylor (nodes u b M m) (aux (width b M) c n)).coeff S)
  · have hr := h.ratio hm
    rw [abs_mul,abs_pow,abs_of_nonneg (zero_le_one.trans hr.1)]
    exact small (abs_nonneg _) (zero_le_one.trans hr.1) h₀ hs hL
      (hr.2.trans (by exact_mod_cast hb)) hh
  · refine le_trans ?_ (approx h hL hN hv hI hc hn' (hz m hm) S hs')
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hn₀ : 1 ≤ M*N := by
      have := h.hm
      exact Nat.mul_pos (by omega) (by omega)
    have hh' : 2 ≤ 28*M*N := by nlinarith only [hn₀]
    exact le_trans (by norm_num : (4:ℝ) ≤ 2^2)
      (pow_le_pow_right₀ (by norm_num) hh')

end Bounds.Entropy.Arch
