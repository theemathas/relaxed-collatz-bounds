import Bounds.LadderClusterHeight

/-!
# Deleting prescribed coefficients of a small multiple

Integer pigeonholing on the vector of coefficients indexed by
the missing positions suffices. The multiplier's height and
degree are both explicit.
-/

namespace Bounds.Ratio
open Polynomial Finset

private def code (G : ℕ) (z : ℤ) (h : |z| ≤ 2^(3*G)) :
    Fin (2^(3*G+2)) :=
  ⟨(z+2^(3*G)).toNat,by
    rw [abs_le] at h
    apply (Int.toNat_lt (by omega)).mpr
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_add]
    have : 0 < (2:ℤ)^(3*G) := by positivity
    norm_num
    omega⟩

private theorem equal_code {G : ℕ} {z w : ℤ}
    {h : |z| ≤ 2^(3*G)} {h' : |w| ≤ 2^(3*G)}
    (he : code G z h = code G w h') : z=w := by
  have h₁ : (z+2^(3*G)).toNat = (w+2^(3*G)).toNat := congrArg Fin.val he
  rw [abs_le] at h h'
  omega

theorem cluster_cancel {G m : ℕ} {P : ℤ[X]} (S : Finset ℕ)
    (hp : Small P G) (hm : m+10 ≤ G) (hs : 4*S.card ≤ m) :
    ∃ B : ℤ[X], B ≠ 0 ∧ B.natDegree ≤ m ∧ Small B G ∧
      Small (P*B) (3*G) ∧ ∀ i ∈ S, (P*B).coeff i = 0 := by
  let V := Fin (m+1) → Fin (2^G)
  have height {B : ℤ[X]} (hB : Small B G) (hd : B.natDegree ≤ m) :
      Small (P*B) (3*G) := by
    rw [mul_comm]
    exact (hB.product hp hd).weaken (by omega)
  let tab (v : V) (i : S) : Fin (2^(3*G+2)) :=
    code G ((P*Box.poly v).coeff i) (height (Box.small v) (Box.degree v) i)
  have hc : Fintype.card (↥S → Fin (2^(3*G+2))) < Fintype.card V := by
    unfold V
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,←pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    calc
      _ ≤ 4*G*S.card := Nat.mul_le_mul_right _ (by omega)
      _ = G*(4*S.card) := by ring
      _ ≤ G*m := Nat.mul_le_mul_left _ hs
      _ < G*(m+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  obtain ⟨v,w,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt tab hc
  obtain ⟨hB,hd,hsmall⟩ := Box.diff hn
  refine ⟨_,hB,hd,hsmall,height hsmall hd,?_⟩
  intro i hi
  have h₀ : (P*Box.poly v).coeff i = (P*Box.poly w).coeff i :=
    equal_code (congrFun he ⟨i,hi⟩)
  rw [mul_sub,coeff_sub,h₀,sub_self]

end Bounds.Ratio
