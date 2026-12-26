import Bounds.EntropyPadicZero
import Bounds.EntropyPadicPropagate

/-! A quantitative elementary 2-adic approximation bound for a
power of 3. The coefficient height enters through its binary logarithm
H. The other parameter L only needs to dominate log₂(k/H). -/

namespace Bounds.Entropy.Padic

variable {A B : ℤ} {H L I J M k v : ℕ}

private lemma box_size (ha : A.natAbs ≤ 2^H) (hb : B.natAbs ≤ 2^H) (hi : I = H*J)
    (u : Fin I × Fin J) : (base A B u).natAbs ≤ 2^(3*I) := by
  simp only [base,Int.natAbs_mul,Int.natAbs_pow,show (3:ℤ).natAbs = 3 from rfl]
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ha _)
    (Nat.pow_le_pow_left hb _)) (three_le _)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← Nat.mul_add,
    Nat.sub_add_cancel u.2.isLt.le,← hi]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma box_mod (hd : (2:ℤ)^v ∣ A*3^k-B) (u : Fin I × Fin J) :
    base A B u ≡ A^J*3^exponent k u [ZMOD 2^v] := by
  have he : B ≡ A*3^k [ZMOD 2^v] := Int.modEq_iff_dvd.mpr hd
  have h := ((he.pow u.2.val).mul_left (A^(J-u.2.val))).mul_right (3^u.1.val)
  rw [mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel u.2.isLt.le,
    mul_assoc (A^J),← pow_mul,← pow_add,Nat.add_comm (k*_)] at h
  exact h

private lemma small_dvd {a : ℤ} {b : ℕ} (h : (2:ℤ)^v ∣ a)
    (ha : a.natAbs ≤ 2^b) (hv : b < v) : a = 0 := by
  by_contra hn
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow] at h
  have h' : 2^v ≤ 2^b := (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) h).trans ha
  exact (Nat.pow_lt_pow_right (by decide) hv).not_ge h'

private lemma rectangle (ha : A.natAbs ≤ 2^H) (hb : B.natAbs ≤ 2^H)
    (ha' : A ≠ 0) (hb' : B ≠ 0) (hh : 0 < H)
    (hm : M = 128*(L+1)) (hj : J = 1024*M) (hi : I = H*J)
    (hk : I ≤ k) (hk' : k ≤ H*2^L)
    (hv : 11*M*(4096*I) ≤ v) (hd : (2:ℤ)^v ∣ A*3^k-B) : False := by
  have hm' : 128 ≤ M := by omega
  have hji : J ≤ I := hi.symm ▸ Nat.le_mul_of_pos_left J hh
  have hi' : 0 < I := by omega
  have hcard : Fintype.card (Fin I × Fin J) ≤ 2^(2*I) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,two_mul,pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (hji.trans Nat.lt_two_pow_self.le)
  have hn (u : Fin I × Fin J) : exponent k u ≤ I*2^L := by
    have h := Nat.mul_le_mul_left k u.2.isLt
    rw [Nat.mul_succ] at h
    calc
      _ ≤ k*J := by unfold exponent; omega
      _ ≤ _ := by rw [hi,mul_right_comm]; exact Nat.mul_le_mul_right _ hk'
  have hz := box_size ha hb hi
  have hs : 2*I + (I + 8*I*M + (L+1)*(128*I) + 3*I*M) ≤ 16*I*M := by
    nlinarith only [Nat.mul_le_mul_right I hm',congrArg (fun x => x*I) hm]
  have hc : (16*I*M+2)*(M*(128*I)) < (8*I*M)*Fintype.card (Fin I × Fin J) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hj]
    have hmi : 1 ≤ I*M := Nat.mul_pos hi' (by omega)
    nlinarith only [hmi,Nat.mul_le_mul_right (I*M) hmi]
  obtain ⟨c,hc,hsize,hzero⟩ := small_moments hcard hn hz hs hc
  have hu : (A^J).natAbs ≤ 2^(4096*I) := by
    rw [Int.natAbs_pow]
    refine (Nat.pow_le_pow_left ha J).trans ?_
    rw [← pow_mul,← hi]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have grow : ∀ S ≤ 4096*I, ∀ m < M, ∀ s < S, form c (exponent k) (base A B) m s = 0 := by
    intro S hS
    induction S with
    | zero => simp
    | succ S ih =>
      by_cases hs : S < 128*I
      · exact fun m hm s h => hzero m hm s (by omega)
      have hprev := ih (by omega)
      intro m hmm s hss
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hss) with h|rfl
      · exact hprev m hmm s h
      have hd' := propagate (box_mod hd) hu (pow_ne_zero _ ha') (by omega) hv hprev m
      have hb' := form_bound hcard hsize hn hz m s
      rw [← Int.natCast_natAbs] at hb'
      apply small_dvd hd' (by exact_mod_cast hb' :
        (form c (exponent k) (base A B) m s).natAbs ≤
          2^(2*I + (I + 8*I*M + (L+1)*s + 3*I*m)))
      have h₁ := Nat.mul_le_mul_left M (not_lt.mp hs)
      have h₂ := Nat.mul_le_mul_left s hm'
      have h₃ := Nat.mul_le_mul_left I hmm.le
      have h₄ := Nat.mul_le_mul_left I hm'
      have h₅ : M*s = 128*(L+1)*s := by rw [hm]
      have : 2*I+(I+8*I*M+(L+1)*s+3*I*m)+s < M*s := by
        nlinarith only [h₁,h₂,h₃,h₄,h₅,hi']
      omega
  apply zero_estimate ha' hb' hk hc _ (grow _ le_rfl)
  rw [Nat.mul_sub]
  have h₀ := Nat.mul_le_mul_left M hji
  rw [hj] at h₀ ⊢
  have : I + I*(1024*M) + M*(1024*M) ≤ M*(4096*I) := by
    nlinarith only [h₀,Nat.mul_le_mul_right I hm']
  omega

/-- If 2^v divides a nonzero A·3^k − B with |A|,|B| ≤ 2^H and
k ≤ H·2^L, then v < 10^12·H·(L+1)^2. -/
theorem bound (ha : A.natAbs ≤ 2^H) (hb : B.natAbs ≤ 2^H)
    (hh : 0 < H) (hk : k ≤ H*2^L)
    (hv : 10^12*H*(L+1)^2 ≤ v)
    (hd : (2:ℤ)^v ∣ A*3^k-B) : A*3^k = B := by
  let M := 128*(L+1)
  let J := 1024*M
  let I := H*J
  have hprec : 11*M*(4096*I) ≤ v := by
    refine le_trans ?_ hv
    unfold I J M
    nlinarith only [Nat.zero_le (H*L^2),Nat.zero_le (H*L),hh]
  have hI : H ≤ I := Nat.le_mul_of_pos_right _ (by unfold J M; positivity)
  have h' : H+2*I+1 < v := by
    have hm : 0 < M := by unfold M; positivity
    nlinarith only [hprec,hI,hh,Nat.mul_le_mul_right I hm]
  by_cases ha' : A = 0
  · rw [ha',zero_mul,zero_sub] at hd
    rw [ha',zero_mul]
    exact (neg_eq_zero.mp (small_dvd hd (by rwa [Int.natAbs_neg] : (-B).natAbs ≤ 2^H)
      (by omega))).symm
  by_cases hb' : B = 0
  · rw [hb',sub_zero] at hd
    have hp : IsCoprime (2:ℤ) 3 := ⟨-1,1,by decide⟩
    exact (ha' (small_dvd (hp.pow.dvd_of_dvd_mul_right hd) ha (by omega))).elim
  rcases lt_or_ge k I with hki|hki
  · apply sub_eq_zero.mp
    apply small_dvd hd _ h'
    refine (Int.natAbs_sub_le ..).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_pow,pow_succ,mul_two]
    apply Nat.add_le_add
    · rw [pow_add]
      exact Nat.mul_le_mul ha ((three_le k).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
    · exact hb.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · exact (rectangle ha hb ha' hb' hh rfl rfl rfl hki hk hprec hd).elim

end Bounds.Entropy.Padic
