import Bounds.LadderInterpolate

/-!
# High order of vanishing and the resulting forbidden grid

Many free coefficients permit clearing the individual denominators
without paying their full least common multiple. For e = n/s this
gives an integer coefficient bound of order exp(O(n log s)).
-/

namespace Bounds.Ladder
open Finset Polynomial

theorem moment_polynomial {U : Finset ℕ} {n s e m : ℕ}
    (hU : U ⊆ range n) (hs : 22 ≤ s) (hn : n ≤ 2^(s^2))
    (hsize : ((ends U).card+1)^2 * s^24 ≤ n)
    (he : e = n/s) (hd : U.card = m+e) :
    ∃ p : ℕ → ℤ, (∃ i ∈ U, p i ≠ 0) ∧
      (∀ i ∈ U, |(p i:ℚ)| ≤ 2^(36*(n*(Nat.log 2 s + 1)))) ∧
      ∀ j, j < m → moment U (fun i => (p i:ℚ)) j = 0 := by
  let q := cutoff n s
  let D := U.card.factorial * cover (s^12) q
  have hs' : 0 < s := by omega
  have h₁ : s^24 ≤ n := (Nat.le_mul_of_pos_left _ (by positivity)).trans hsize
  have h₂ : s^12 ≤ n :=
    (Nat.pow_le_pow_right hs' (by decide : 12 ≤ 24)).trans h₁
  have h₃ : s ≤ n := (Nat.le_self_pow (by decide : 12 ≠ 0) _).trans h₂
  have he' : 0 < e := by
    rw [he]
    exact (Nat.le_div_iff_mul_le hs').mpr (by simpa using h₃)
  have ha : (∏ i ∈ U, adjust U q i) < 2^(4*n*e) := by
    rw [he]
    exact adjust_product hU hs hn hsize
  obtain ⟨P,f,hP,hf,hf'⟩ := small_polynomial hU he' (by omega) ha

  let p (i : ℕ) := ((D:ℤ)*f i)/(lag U i)
  have clear (i : ℕ) (hi : i ∈ U) : p i * lag U i = (D:ℤ)*f i := by
    apply Int.ediv_mul_cancel
    have hdv : (lag U i).natAbs ∣ D * adjust U q i :=
      lag_dvd hU hi (cutoff_lower hs').le
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul,Int.natAbs_natCast]
    have ht := Int.natAbs_dvd_natAbs.mpr (hf' i hi).2.2
    rw [Int.natAbs_natCast] at ht
    exact hdv.trans (Nat.mul_dvd_mul_left _ ht)
  refine ⟨p,?_,?_,?_⟩
  · obtain ⟨i,hi,hi'⟩ := hf
    refine ⟨i,hi,?_⟩
    have hD : 0 < D := Nat.mul_pos (Nat.factorial_pos _) (cover_pos _ _)
    have hp : (D:ℤ)*f i ≠ 0 := mul_ne_zero (by positivity) hi'
    rw [← clear i hi] at hp
    exact left_ne_zero_of_mul hp
  · intro i hi
    have h := congrArg Int.natAbs (clear i hi)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at h
    have hl : 0 < (lag U i).natAbs := by have := lag_nonzero U i; omega
    have hp : (p i).natAbs ≤ 2^(36*(n*(Nat.log 2 s + 1))) := by
      apply le_of_mul_le_mul_right _ hl
      rw [h]
      calc
        _ ≤ (2^(2*n) * (lag U i).natAbs) *
              2^(28*(n*(Nat.log 2 s + 1))) * 2^(6*n) :=
          Nat.mul_le_mul (Nat.mul_le_mul (lag_bound hU hi) (cover_small h₂)) (hf' i hi).2.1
        _ = (2^(2*n) * 2^(28*(n*(Nat.log 2 s + 1))) * 2^(6*n)) *
              (lag U i).natAbs := by ac_rfl
        _ ≤ _ := by
          apply Nat.mul_le_mul_right
          rw [← pow_add,← pow_add]
          have hn' : n ≤ n*(Nat.log 2 s + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          exact Nat.pow_le_pow_right (by decide) (by omega)
    have hq : (((p i).natAbs:ℕ):ℚ) ≤ 2^(36*(n*(Nat.log 2 s + 1))) :=
      by exact_mod_cast hp
    rwa [Nat.cast_natAbs,Int.cast_abs] at hq
  · intro j hj
    have hz := lagrange_vanish (U:=U) (P:=P) (j:=j) (by omega)
    unfold moment
    rw [← mul_zero (D:ℚ), ← hz, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hl : (lag U i:ℚ) ≠ 0 := by exact_mod_cast lag_nonzero U i
    have hp : (p i:ℚ) * lag U i = (D:ℚ)*f i := by exact_mod_cast clear i hi
    rw [(hf' i hi).1, ← mul_div_assoc, ← mul_assoc, ← hp]
    field_simp

theorem span_estimate_of_log {s h L n : ℕ} (hs : 1000000 ≤ s) (h₁ : s*(Nat.log 2 s + 1) ≤ h)
    (h₂ : h ≤ L/s) (hn : n = span L h) :
    s ≤ n ∧ 16*L ≤ h*n ∧ h*n ≤ 32*L ∧ n*(Nat.log 2 s + 1) ≤ 64*(L/s) := by
  have hs1 : s ≤ h := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans h₁
  have hpos : 0 < s := by omega
  have hsL : h*s ≤ L := (Nat.le_div_iff_mul_le hpos).mp h₂
  have hs' : s ≤ L/h := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [Nat.mul_comm])
  have hL : h ≤ L := (Nat.le_mul_of_pos_right h hpos).trans hsL
  unfold span at hn
  have htop : h*n ≤ 32*L := by
    rw [hn, mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le L h)
  refine ⟨by omega,?_,htop,?_⟩
  · rw [hn, mul_left_comm]
    have := div_half (by omega) hL
    omega
  · apply le_of_mul_le_mul_left _ hpos
    calc
      _ = s*(Nat.log 2 s + 1) * n := by ring
      _ ≤ h*n := Nat.mul_le_mul_right n h₁
      _ ≤ 32*L := htop
      _ ≤ 64*(s*(L/s)) := by have := div_half hpos (hs1.trans hL); omega
      _ = _ := by ring

/-- Stronger grid obstruction when the good indices consist of few runs. -/
theorem no_moment_grid {s h L n : ℕ} {U : Finset ℕ} {r T : ℚ}
    (hs : 1000000 ≤ s) (h₁ : s*(Nat.log 2 s + 1) ≤ h) (h₂ : h ≤ L/s)
    (hn : n = span L h) (hmax : n ≤ 2^(s^2))
    (hsize : ((ends U).card+1)^2 * s^24 ≤ n)
    (hU : U ⊆ Finset.range n) (hd : n ≤ 2*U.card)
    (hr : 1 < r) (hr' : 2^h * (r-1) ≤ 1) (hl : 1 ≤ 2^(h+2) * ((r-1)/r))
    (hT : |T| ≤ 2^(2*L)) (hT' : 2^(L/2) ≤ T)
    (hg : ∀ i ∈ U, Near (gap L s) (tolerance L s) (T * r^i)) :
    False := by
  obtain ⟨hsn,hn₁,hn₂,hn₃⟩ := span_estimate_of_log hs h₁ h₂ hn
  have hp : 0 < s := by omega
  have hL : s ≤ L := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    (h₁.trans (h₂.trans (Nat.div_le_self _ _)))
  obtain ⟨hR,hR'⟩ := scale_coarse hs hL
  have hn₄ : n ≤ 64*(L/s) := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hn₃
  let e := n/s
  let m := U.card-e
  let P := 36*(n*(Nat.log 2 s + 1))
  have he₁ : s*e ≤ n := Nat.mul_div_le _ _
  have he₃ : 4*e ≤ n := (Nat.mul_le_mul_right _ (by omega : 4 ≤ s)).trans he₁
  have hem : U.card = m+e := by unfold m; omega
  have hm : 4*L ≤ h*m := by
    have hm₁ : n ≤ 4*m := by omega
    have hm₂ : h*n ≤ 4*(h*m) := by
      rw [mul_left_comm 4 h]
      exact Nat.mul_le_mul_left _ hm₁
    omega
  have hpoly := moment_polynomial hU (by omega : 22 ≤ s) hmax hsize (e:=e) rfl hem
  have he₄ : h*e ≤ 64*(L/s) := by
    apply le_of_mul_le_mul_left _ hp
    rw [Nat.mul_left_comm, Nat.mul_left_comm s 64]
    have hh := Nat.mul_le_mul_left h he₁
    have := div_half hp hL
    omega
  have he₅ : (h+2)*(e+1) ≤ 195*(L/s) := by
    rw [Nat.mul_succ, Nat.add_mul]
    omega
  have hP : P ≤ 2304*(L/s) := by unfold P; omega
  refine forbidden_of_polynomial (m:=m) (e:=e) hU hem.le hpoly hg hr hr' hl hT ?_ ?_ ?_
  · refine lt_of_lt_of_le (pow_lt_pow_right₀ (by norm_num) ?_) hT'
    unfold tolerance
    omega
  · rw [Nat.add_mul]
    omega
  · unfold gap tolerance
    omega

end Bounds.Ladder
