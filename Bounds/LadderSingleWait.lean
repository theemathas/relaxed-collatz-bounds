import Bounds.LadderSingleStep

/-!
# Exact binary agreement potential

A parity mismatch sends the gap on a symmetric one-step walk.
Before that happens the expected waiting potential drops by one
at each revealed bit. The extra unit of weight on the highest
congruence accounts for the possibility of a longer agreement.
-/

namespace Bounds.Single
open RelaxedCollatz Density Finset

variable {k x y s i : ℕ}

private theorem higher {a b h : ℕ} {z : ℤ} (hh : 0 < h)
    (he : (b:ℤ)-a = h*z) :
    (a ≡ b [MOD h*2]) ↔ (2:ℤ) ∣ z := by
  rw [Nat.modEq_iff_dvd,he,Int.natCast_mul,Nat.cast_ofNat]
  exact mul_dvd_mul_iff_left (by positivity)

private theorem switch {a b v w h : ℕ} (hh : 0 < h)
    (hd : v ≡ w [MOD h]) (hn : ¬ v ≡ w [MOD h*2]) :
    (if a ≡ b [MOD h*2] then 1 else 0) +
      (if a+v ≡ b+w [MOD h*2] then 1 else 0) =
        if a ≡ b [MOD h] then 1 else 0 := by
  by_cases hab : a ≡ b [MOD h]
  swap
  · have h₁ : ¬ a ≡ b [MOD h*2] := fun q => hab (q.of_dvd (dvd_mul_right ..))
    have h₂ : ¬ a+v ≡ b+w [MOD h*2] :=
      fun q => hab (hd.add_right_cancel (q.of_dvd (dvd_mul_right ..)))
    simp [h₁,h₂,hab]
  rw [if_pos hab]
  obtain ⟨j,hj⟩ := Nat.modEq_iff_dvd.mp hab
  obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp hd
  have hjz : (↑(b+w):ℤ)-↑(a+v)=h*(j+z) := by push_cast; rw [mul_add,←hj,←hz]; ring
  have hz' := mt (higher hh hz).mpr hn
  simp only [higher hh hj,higher hh hjz]
  split <;> split <;> omega

theorem agree_half (hk : 0 < k) (hs : s%2 ≠ 0) (x y : ℕ) :
    agree x y (ν k+1) + agree (x+3^k*s) (y+s) (ν k+1) = agree x y (ν k) := by
  have he : 1 ≡ 3^k [MOD 2^(ν k)] :=
    (Nat.modEq_iff_dvd' (pow_lt hk).le).mpr ((ν_dvd hk _).mpr le_rfl)
  have hd : 3^k*s ≡ s [MOD 2^(ν k)] := by simpa using he.symm.mul_right s
  have hn : ¬ 3^k*s ≡ s [MOD 2^(ν k)*2] := by
    intro ht
    rw [← pow_succ] at ht
    have hc : Nat.Coprime 2 s := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
    have h' : 1 ≡ 3^k [MOD 2^(ν k+1)] :=
      Nat.ModEq.cancel_left_of_coprime (hc.pow_left _) (by simpa [mul_comm] using ht.symm)
    have := (ν_dvd hk _).mp ((Nat.modEq_iff_dvd' (pow_lt hk).le).mp h')
    omega
  unfold agree
  rw [pow_succ]
  exact switch (by positivity) hd hn

theorem W_step (hk : 0 < k) (h : x%2 = y%2) (hs : s%2 ≠ 0) :
    W k (step x) (step y) + W k (step (x+3^k*s)) (step (y+s)) + 2 = 2*W k x y := by
  have hx : (x+3^k*s)%2 = (y+s)%2 := by
    rw [Nat.add_mod,Nat.mul_mod,three_pow_odd,one_mul,h,Nat.add_mod y,Nat.mod_mod]
  have h₀ := W_one k h
  have h₁ := W_one k hx
  rw [W_shift k x y s hk,agree_shift x y s hk le_rfl] at h₁
  have h₂ := agree_half hk hs x y
  omega

#print axioms W_step
#print axioms ν_sum

end Bounds.Single
