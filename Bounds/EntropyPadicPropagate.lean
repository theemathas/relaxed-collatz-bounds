import Bounds.EntropyPadicCost
import Bounds.EntropyPadicMoment
import Mathlib.Data.Int.ModEq

/-! Extrapolation of vanishing binomial moments by Taylor interpolation
at the odd nodes 1, 3, ..., 3^(M−1). The coefficients z need only
agree with scaled powers of 3 modulo the stipulated power of 2. -/

noncomputable section
namespace Bounds.Entropy.Padic
open Finset Polynomial

variable {ι : Type} [Fintype ι] {c z : ι → ℤ} {n : ι → ℕ}
    {S M N v : ℕ} {U : ℤ}

private def poly (c : ι → ℤ) (n : ι → ℕ) : ℤ[X] :=
  ∑ i, monomial (n i) (c i)

private lemma congruence (hz : ∀ i, z i ≡ U * 3^n i [ZMOD 2^v]) (c : ι → ℤ) (m s : ℕ) :
    form c n z m s ≡ U^m * ((3:ℤ)^m)^s *
      (taylor ((3:ℤ)^m) (poly c n)).coeff s [ZMOD 2^v] := by
  rw [taylor_coeff,poly,map_sum,eval_finset_sum,mul_sum,Int.modEq_iff_dvd,
    form,← sum_sub_distrib]
  apply dvd_sum
  intro i _
  rw [hasseDeriv_monomial,eval_monomial,← Int.modEq_iff_dvd]
  by_cases hs : s ≤ n i
  · have hpow : ((3:ℤ)^m)^s * ((3:ℤ)^m)^(n i-s) = ((3:ℤ)^n i)^m := by
      rw [← pow_add, Nat.add_sub_of_le hs, ← pow_mul, ← pow_mul, Nat.mul_comm]
    refine ((hz i).pow m).mul_left _ |>.trans ?_
    rw [Int.modEq_iff_dvd,mul_pow,← hpow]
    convert dvd_zero ((2:ℤ)^v) using 1
    ring
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp hs)]

lemma three_le (m : ℕ) : 3^m ≤ (2:ℕ)^(2*m) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

private lemma factor_size (hU : U.natAbs ≤ 2^N) {m s : ℕ} (hm : m < M) (hs : s < N) :
    (U^m * ((3:ℤ)^m)^s).natAbs ≤ 2^(3*M*N) := by
  simp only [Int.natAbs_mul,Int.natAbs_pow,show (3:ℤ).natAbs = 3 from rfl]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left hU m)
    (Nat.pow_le_pow_left (three_le m) s)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [Nat.mul_le_mul_left N hm.le,
    Nat.mul_le_mul hm.le hs.le]

/-- If the first S moments vanish on every row, the next one is
divisible by at least 2^((M−1)S). -/
theorem propagate (hz : ∀ i, z i ≡ U * 3^n i [ZMOD 2^v])
    (hU : U.natAbs ≤ 2^N) (hu : U ≠ 0) (hs : S ≤ N)
    (hv : 11*M*N ≤ v)
    (h : ∀ m < M, ∀ s < S, form c n z m s = 0) (m : ℕ) :
    (2:ℤ)^(M*S-S) ∣ form c n z m S := by
  let t := (range M).image (fun i => (3:ℤ)^i)
  let a := S • t.val
  have hmem {x : ℤ} (hx : x ∈ a) : ∃ i < M, (3:ℤ)^i = x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show x ∈ t from Multiset.mem_of_mem_nsmul hx)
    exact ⟨i,mem_range.mp hi,rfl⟩
  have hcard : a.card = M*S := by
    have hi : Function.Injective (fun i : ℕ => (3:ℤ)^i) :=
      (pow_right_strictMono₀ (show (1:ℤ)<3 by decide)).injective
    rw [show a = S • t.val from rfl, Multiset.card_nsmul, ← Finset.card_def,
      show t.card = M by unfold t; rw [card_image_of_injective _ hi,card_range], Nat.mul_comm]
  have hbound {x : ℤ} (hx : x ∈ a) : 0 ≤ x ∧ x ≤ ((2^(2*M):ℕ):ℤ) := by
    obtain ⟨i,hi,rfl⟩ := hmem hx
    exact ⟨by positivity, by exact_mod_cast
      (Nat.pow_le_pow_right (by decide) hi.le).trans (three_le M)⟩
  have hsmall (x : ℤ) (hx : x ∈ a) (y : ℤ) (hy : y ∈ a) :
      weight (2*M) x y ≤ 2*M := by
    by_cases hxy : x = y
    · simp [weight,hxy]
    rw [weight,if_neg hxy]
    apply val_le (sub_ne_zero.mpr hxy)
    have := hbound hx
    have := hbound hy
    omega
  have hodd (i : ℕ) : Odd ((3:ℤ)^i) := (show Odd (3:ℤ) from ⟨1,rfl⟩).pow
  have heven (y : ℤ) (hy : y ∈ a) : 2 ∣ (3:ℤ)^m-y := by
    obtain ⟨i,_,rfl⟩ := hmem hy
    exact ((hodd m).sub_odd (hodd i)).two_dvd
  have hprec : a.card + 7*M*S + 3*M*N ≤ v := by
    rw [hcard]
    refine le_trans ?_ hv
    nlinarith only [Nat.mul_le_mul_left M hs]
  have hp : ∀ x ∈ a, ∀ s < a.count x,
      (2:ℤ)^(a.card+cost (2*M) a x) ∣ (taylor x (poly c n)).coeff s := by
    intro x hx s hs'
    have hxs := Multiset.mem_of_mem_nsmul hx
    rw [show a = S • t.val from rfl,Multiset.count_nsmul,
      Multiset.count_eq_one_of_mem t.nodup hxs,mul_one] at hs'
    have hc : cost (2*M) a x ≤ 7*M*S := geometric_cost M S x hxs
    obtain ⟨i,hi,rfl⟩ := hmem hx
    have hd := (congruence hz c i s).dvd_iff.mp (by rw [h i hi s hs']; exact dvd_zero _)
    exact strip (by exact mul_ne_zero (pow_ne_zero _ hu) (by positivity))
      (factor_size hU hi (hs'.trans_le hs)) ((pow_dvd_pow _ (by omega)).trans hd)
  have hd := weighted_bound a hsmall heven hp S
  rw [hcard] at hd
  have hv' : M*S-S ≤ v := by rw [hcard] at hprec; omega
  exact ((congruence hz c m S).of_dvd (pow_dvd_pow _ hv')).dvd_iff.mpr
    (dvd_mul_of_dvd_right hd _)

end Bounds.Entropy.Padic
