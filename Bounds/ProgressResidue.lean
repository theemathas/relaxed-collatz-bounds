import Bounds.LiftReturn

/-! Which terminal ternary residue forces an initial ternary
progression? The change in the residue is independent of the word. -/
noncomputable section
namespace Bounds.Progress
open Resample Tao Finset

variable {x a y b e r i j k : ℕ} {w : Word}

def shifted (r e b k : ℕ) (w : Word) :=
  (res (e+r) b w + 3^r*k)%3^(e+r)

theorem split_res (r e b k : ℕ) (w : Word) :
    ∃ i < 3^e, shifted r e b k w = res r b w + 3^r*i := by
  let v := shifted r e b k w
  have hv : v < 3^(e+r) := Nat.mod_lt _ (by positivity)
  have he : v ≡ res (e+r) b w + 3^r*k [MOD 3^r] :=
    (Nat.mod_modEq ..).of_dvd (pow_dvd_pow 3 (show r ≤ e+r by omega))
  have hf : v ≡ res r b w [MOD 3^r] := by
    apply he.trans
    apply Nat.ModEq.trans (b:=res (e+r) b w)
    · simp [Nat.ModEq]
    exact res_iff.mpr ((res_mod ..).of_dvd (pow_dvd_pow 3 (by omega)))
  have hh : v % 3^r = res r b w := Eq.trans hf (Nat.mod_eq_of_lt (res_lt ..))
  refine ⟨v/3^r,?_,by rw [←hh];exact (Nat.mod_add_div ..).symm⟩
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  rwa [←pow_add]

theorem multiplier (e a b : ℕ) :
    ∃ k, 2^b*k ≡ 2*a+1 [MOD 3^e] := by
  let z := ((i2 e)^b*(2*a+1) % (3:ℤ)^e)
  have hp : 0 ≤ z := Int.emod_nonneg _ (by positivity)
  refine ⟨z.toNat,?_⟩
  rw [←Int.natCast_modEq_iff]
  push_cast
  rw [Int.toNat_of_nonneg hp]
  have h : z ≡ i2 e^b*(2*a+1) [ZMOD 3^e] := Int.mod_modEq ..
  apply (h.mul_left _).trans
  rw [←mul_assoc]
  simpa using (i2_norm e b).mul_right ((2:ℤ)*a+1)

theorem shifted_post (hw : w ∈ words b r) (hr : 0 < r)
    (hk : 2^b*k ≡ 2*a+1 [MOD 3^e])
    (hv : shifted r e b k w = res r b w + 3^r*i) (j : ℕ) :
    post r e b w i j ≡ a [MOD 3^e] := by
  have hy : place r e b w i j ≡ res (e+r) b w + 3^r*k [MOD 3^(e+r)] := by
    unfold place
    rw [←hv]
    exact (site_mod ..).trans (Nat.mod_modEq ..)
  have h := hy.mul_left (2^b)
  rw [post_eq hr hw,mul_add (2^b),mul_left_comm (2^b) (3^r),add_comm _ (value w)] at h
  have hl : 3^r*(2^b*k) ≡ 3^r*(2*a+1) [MOD 3^(e+r)] := by
    rw [add_comm e,pow_add]
    exact hk.mul_left' _
  have hf := h.trans ((res_mod ..).add hl)
  have hu := Nat.ModEq.add_left_cancel' (value w) hf
  rw [add_comm e,pow_add] at hu
  have hc := Nat.ModEq.mul_left_cancel' (by positivity : (3:ℕ)^r ≠ 0) hu
  exact Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 3 2 by decide).pow_left e)
    (Nat.ModEq.add_right_cancel' 1 hc)

end Bounds.Progress
