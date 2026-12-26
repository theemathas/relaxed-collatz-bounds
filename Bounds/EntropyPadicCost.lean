import Bounds.EntropyPadicJets

/-! Interpolation cost at powers of 3 via lifting the exponent and
Legendre's factorial bound. -/

namespace Bounds.Entropy.Padic
open Finset

private lemma val_three {n : ℕ} (hn : 0 < n) :
    padicValNat 2 (3^n-1) ≤ 3 + padicValNat 2 n := by
  have hp := Nat.one_lt_pow hn.ne' (show 1 < 3 by decide)
  have hq : 3^(2*n)-1 = (3^n-1)*(3^n+1) := by
    rw [two_mul,pow_add,Nat.sub_mul,mul_add,one_mul,mul_one]
    omega
  have h := padicValNat.pow_two_sub_one (x:=3) (n:=2*n) (by decide)
    (by decide) (by omega) (by exact even_two_mul _)
  rw [hq,padicValNat.mul (by omega) (by omega),padicValNat.mul (by decide) hn.ne',
    padicValNat.self (by decide), show 3+1 = 2*2 by decide,
    padicValNat.mul (by decide) (by decide),padicValNat.self (by decide)] at h
  omega

private lemma val_diff {i j : ℕ} (h : i < j) :
    padicValNat 2 ((3:ℤ)^j-3^i).natAbs ≤ 3 + padicValNat 2 (j-i) := by
  have he : ((3:ℤ)^j-3^i).natAbs = 3^i*(3^(j-i)-1) := by
    rw [Nat.mul_sub,mul_one,← pow_add,Nat.add_sub_of_le h.le]
    have h' : (3:ℕ)^i ≤ 3^j := Nat.pow_le_pow_right (by decide) h.le
    have he : (3:ℤ)^j-3^i = ((3^j-3^i:ℕ):ℤ) := by rw [Nat.cast_sub h']; simp
    rw [he,Int.natAbs_natCast]
  have hp := Nat.one_lt_pow (show j-i ≠ 0 by omega) (show 1 < 3 by decide)
  rw [he,padicValNat.mul (by positivity) (by omega),padicValNat.pow i (by decide),
    padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by decide),mul_zero,zero_add]
  exact val_three (by omega)

private lemma factorial_sum (M : ℕ) :
    (∑ i ∈ range (M+1), padicValNat 2 i) ≤ M := by
  have : (∑ i ∈ range (M+1), padicValNat 2 i) = padicValNat 2 M.factorial := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ,ih,Nat.factorial_succ,padicValNat.mul (by omega)
        (Nat.factorial_ne_zero _),add_comm]
  rw [this]
  exact padicValNat_factorial_le 2 M

private lemma partial_cost (M : ℕ) (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ∈ s, f i ≤ M) (hi : Set.InjOn f s) :
    (∑ i ∈ s, padicValNat 2 (f i)) ≤ M := by
  rw [← sum_image hi]
  refine (sum_le_sum_of_subset ?_).trans (factorial_sum M)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.lt_succ_of_le (hf i hi))

private lemma row_cost {M i : ℕ} (hi : i < M) :
    (∑ j ∈ range M, weight (2*M) (3^i) (3^j)) ≤ 7*M := by
  let a := (range M).filter fun j => i < j
  let b := (range M).filter fun j => j < i
  have h₀ : (∑ j ∈ a, padicValNat 2 (j-i)) ≤ M := by
    apply partial_cost M a (fun j => j-i)
    · intro j hj
      have := mem_range.mp (mem_filter.mp hj).1
      omega
    · intro j hj j' hj' hh
      have := (mem_filter.mp (mem_coe.mp hj)).2
      have := (mem_filter.mp (mem_coe.mp hj')).2
      dsimp only at hh
      omega
  have h₁ : (∑ j ∈ b, padicValNat 2 (i-j)) ≤ M := by
    apply partial_cost M b (fun j => i-j)
    · intro j _
      omega
    · intro j hj j' hj' hh
      have := (mem_filter.mp (mem_coe.mp hj)).2
      have := (mem_filter.mp (mem_coe.mp hj')).2
      dsimp only at hh
      omega
  have h₂ : (∑ j ∈ range M, if j=i then 2*M else 0) = 2*M := by
    simp [hi]
  unfold a at h₀
  unfold b at h₁
  rw [sum_filter] at h₀ h₁
  have hs : (∑ _j ∈ range M, (3:ℕ)) = M*3 := by simp
  have hp : Function.Injective (fun i : ℕ => (3:ℤ)^i) :=
    (pow_right_strictMono₀ (show (1:ℤ)<3 by decide)).injective
  refine le_trans (sum_le_sum (g := fun j =>
      3 + (if j=i then 2*M else 0) +
        (if i<j then padicValNat 2 (j-i) else 0) +
        (if j<i then padicValNat 2 (i-j) else 0)) ?_) ?_
  · intro j _
    dsimp only
    rcases lt_trichotomy i j with h|rfl|h
    · rw [weight,if_neg (hp.ne h.ne),if_pos h]
      have := val_diff h
      rw [← neg_sub,Int.natAbs_neg]
      omega
    · simp [weight]
    · rw [weight,if_neg (hp.ne h.ne'),if_pos h]
      have := val_diff h
      omega
  · rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,hs,h₂]
    omega

theorem geometric_cost (M S : ℕ) (x : ℤ)
    (hx : x ∈ (range M).image (fun i => (3:ℤ)^i)) :
    cost (2*M) (S • ((range M).image (fun i => (3:ℤ)^i)).val) x ≤ 7*M*S := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hp : Function.Injective (fun i : ℕ => (3:ℤ)^i) :=
    (pow_right_strictMono₀ (show (1:ℤ)<3 by decide)).injective
  rw [cost,Multiset.map_nsmul,Multiset.sum_nsmul,smul_eq_mul,Nat.mul_comm S]
  apply Nat.mul_le_mul_right
  change (∑ j ∈ (range M).image (fun i => (3:ℤ)^i), weight (2*M) (3^i) j) ≤ _
  rw [sum_image hp.injOn]
  exact row_cost (mem_range.mp hi)

end Bounds.Entropy.Padic
