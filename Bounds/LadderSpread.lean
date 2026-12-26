import Bounds.LadderSpreadKernel
import Mathlib.Data.Nat.ModEq

/-!
# Spreading bounded integer combinations of powers

A gap in all simultaneous rational approximations up to denominator
2^(2L) gives 2^L separated values. The construction first covers a
grid of the circle and then uses four integer translates per point.
-/

namespace Bounds.Spread
open Finset

private def shift {N : ℕ} (a : Fin N → ℤ) (j : Fin N) (k : ℕ) (i : Fin N) : ℤ :=
  a i + if i = j then k else 0

private theorem shift_linear {N : ℕ} (hN : 0 < N) (r : ℚ) (a : Fin N → ℤ) (k : ℕ) :
    linear r (shift a ⟨0,hN⟩ k) = linear r a + k := by
  unfold linear shift
  push_cast
  simp [add_mul,ite_mul,sum_add_distrib]

private theorem shift_bound {N B : ℕ} (a : Fin N → ℤ) (j : Fin N)
    (ha : ∀ i, (a i).natAbs ≤ B) {k : ℕ} (hk : k < 4) (i : Fin N) :
    (shift a j k i).natAbs ≤ B+4 := by
  have h := ha i
  unfold shift
  split <;> omega

private theorem lift_grid {N B H Q : ℕ} {r : ℚ} (hN : 0 < N) (hQ : 0 < Q)
    (hH : H=4*Q)
    (h : ∀ y : ℚ, ∃ a : Fin N → ℤ, (∀ i, (a i).natAbs ≤ B) ∧
      ∃ z : ℤ, (H:ℚ)*|linear r a-y-z| < 1) :
    ∃ a : Fin H → Fin N → ℤ, (∀ u i, (a u i).natAbs ≤ B+4) ∧
      ∃ m : Fin H → ℤ, Function.Injective m ∧
        ∀ u, |(H:ℚ)*linear r (a u) - 4*m u| < 1 := by
  have exists_grid (j : ℕ) := h ((j:ℚ)/Q)
  choose b hb z hz using exists_grid
  let a := fun u : Fin H => shift (b (u.val%Q)) ⟨0,hN⟩ (u.val/Q)
  let m := fun u : Fin H => (u.val:ℤ)+Q*z (u.val%Q)
  refine ⟨a,?_,m,?_,?_⟩
  · intro u
    apply shift_bound _ _ (hb _)
    exact (Nat.div_lt_iff_lt_mul hQ).mpr (hH ▸ u.isLt)
  · intro u v he
    have hd : (Q:ℤ) ∣ (v.val:ℤ)-u.val := by
      unfold m at he
      exact ⟨z (u.val%Q)-z (v.val%Q),by linarith⟩
    have he' : u.val%Q = v.val%Q := Nat.modEq_iff_dvd.mpr hd
    unfold m at he
    rw [he'] at he
    exact Fin.ext (by omega)
  · intro u
    have hmod : ((u.val%Q:ℕ):ℚ) + Q*((u.val/Q:ℕ):ℚ) = u.val :=
      by exact_mod_cast Nat.mod_add_div u.val Q
    unfold a m
    rw [shift_linear]
    push_cast
    apply lt_of_eq_of_lt _ (hz (u.val%Q))
    nth_rw 2 [← abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) H)]
    rw [← abs_mul]
    congr 1
    have he : (H:ℚ) = 4*Q := by exact_mod_cast hH
    rw [he]
    field_simp
    linarith

private theorem separated {N H : ℕ} {r : ℚ} {a : Fin H → Fin N → ℤ} {m : Fin H → ℤ}
    (hinj : Function.Injective m)
    (h : ∀ u, |(H:ℚ)*linear r (a u) - 4*m u| < 1)
    (u v : Fin H) (huv : u ≠ v) :
    1 ≤ (H:ℚ) * |∑ i, ((a u i:ℚ)-a v i)*r^i.val| := by
  have hu := abs_lt.mp (h u)
  have hv := abs_lt.mp (h v)
  simp only [sub_mul,sum_sub_distrib]
  change 1 ≤ (H:ℚ) * |linear r (a u)-linear r (a v)|
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) H), ← abs_mul, mul_sub]
  rcases lt_or_gt_of_ne (hinj.ne huv) with h|h
  · have hm : (m u:ℚ)+1 ≤ m v := by exact_mod_cast (show m u+1 ≤ m v by omega)
    exact le_trans (by linarith) (neg_le_abs _)
  · have hm : (m v:ℚ)+1 ≤ m u := by exact_mod_cast (show m v+1 ≤ m u by omega)
    exact le_trans (by linarith) (le_abs_self _)

end Bounds.Spread

namespace Bounds
open Spread

theorem spread {N L G : ℕ} {r : ℚ} (hN : 0 < N) (hG : 100000 ≤ G) (hL : G ≤ L)
    (hsize : 1000*(L+N+1) ≤ 2^(G/1000))
    (hgap : ∀ T : ℕ, 1 ≤ T → T ≤ 2^(2*L) → ∃ i : Fin N,
      ∀ y : ℤ, 1 < 2^(G/100) * |T*r^i.val - (y:ℚ)|) :
    ∃ a : Fin (2^L) → Fin N → ℤ, (∀ u i, (a u i).natAbs ≤ 2^(G/8)) ∧
      ∀ u v, u ≠ v → 1 ≤ 2^L * |∑ i, ((a u i:ℚ)-a v i)*r^i.val| := by
  let D := 2^(G/100)
  let K := 2*L+1
  let Q := 2^(L-2)
  have hD : 0 < D := by unfold D; positivity
  have hQ : 0 < Q := by unfold Q; positivity
  have hQ' : 2^L = 4*Q := by
    rw [show L=L-2+2 by omega,pow_add,mul_comm]
    rfl
  have hM : 2^(2*L) = (2^L)^2 := by rw [mul_comm 2 L,pow_mul]
  have hK : 2^K = 2 * 2^(2*L) := pow_succ' 2 _
  have hc (T : ℕ) (hT : 1 ≤ T) (ht : T ≤ 2^(2*L)) :
      ∃ i : Fin N, ∀ z : ℤ, 1 ≤ (D:ℚ)*|T*r^i.val-z| := by
    obtain ⟨i,hi⟩ := hgap T hT ht
    exact ⟨i,fun z => by simpa [D] using (hi z).le⟩
  obtain ⟨a,ha,m,hinj,hm⟩ := lift_grid hN hQ hQ' (walk_cover hD (by positivity) hM hK hc)
  have hb : K*D+4 ≤ 2^(G/8) := by
    calc
      _ ≤ (K+4)*D := by rw [add_mul K 4]; omega
      _ ≤ 2^(G/1000)*D := Nat.mul_le_mul_right _ (by unfold K; omega)
      _ ≤ _ := by
        unfold D
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨a,fun u i => (ha u i).trans hb,?_⟩
  intro u v huv
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using separated hinj hm u v huv

end Bounds
