import Bounds.RowCount

/-! Few bit lengths can support even one long sparse congruence.
The bit-length sets here are independent of the chosen descent path. -/
namespace Bounds.Compression
open Finset RelaxedCollatz

variable {J K L A P r x y a b : ℕ}

theorem vanish_ratio (D y : ℕ) (ha : a ≤ A) (hb : P ≤ b) :
    Vanishes A P ((D:ℚ) * ratio a b * y) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨(3:ℤ)^i * 2^j * D * y,?_⟩
  unfold ratio
  push_cast
  rw [pow_add,pow_add]
  field_simp

def Exceptional (J K L r : ℕ) : Prop :=
  ∃ x y a b : ℕ, 0 < x ∧ Nat.log 2 x = r ∧ a ≤ K*L ∧ 4*L ≤ b ∧
    SparseEq J K (L-1) x y a b

open scoped Classical in
noncomputable def bad (J K L : ℕ) := (range L).filter (Exceptional J K L)

theorem mem_bad : r ∈ bad J K L ↔ r < L ∧ Exceptional J K L r := by
  simp [bad]

theorem build_table (J K L : ℕ) :
    ∃ T : Table J, (∀ r ∈ bad J K L, T.Good (K+1) L r) ∧
      T.ModSpan univ (bad J K L) ((K+1)*L) (4*L) := by
  have aux : ∀ r ∈ bad J K L, ∃ (x y a b D : ℕ) (c : Fin J → ℤ) (i j : Fin J → ℕ),
      0 < x ∧ Nat.log 2 x = r ∧ a ≤ K*L ∧ 4*L ≤ b ∧
      0 < D ∧ D ≤ K ∧
      (∀ t, (c t).natAbs ≤ K ∧ i t ≤ K*L ∧ j t ≤ K*L ∧
        1 ≤ K * ratio (i t) (j t) ∧ ratio (i t) (j t) ≤ K) ∧
      (D:ℚ)*x + ∑ t, (c t:ℚ)*ratio (i t) (j t) = D * ratio a b * y := by
    intro r hr
    obtain ⟨hlt,x,y,a,b,hx,hlog,ha,hb,D,c,i,j,hD,hDK,ht,h⟩ := mem_bad.mp hr
    rw [Nat.sub_add_cancel (by omega : 1 ≤ L)] at ht
    exact ⟨x,y,a,b,D,c,i,j,hx,hlog,ha,hb,hD,hDK,ht,h⟩
  choose! x y a b D c i j h using aux
  let T : Table J := ⟨fun r => (D r:ℤ)*x r,c,i,j⟩
  refine ⟨T,?_,fun _ => -1,?_⟩
  · intro r hr
    obtain ⟨hx,hlog,_,_,hd,hk,ht,_⟩ := h r hr
    have h₂ := two_self K
    have hK := h₂.trans (two_mono (show K ≤ K+1 by omega))
    have hKL := Nat.mul_le_mul_right L (Nat.le_succ K)
    have hz : |(T.z r:ℚ)| = (D r:ℚ)*x r := by
      dsimp [T]
      push_cast
      exact abs_of_nonneg (by positivity)
    refine ⟨(mem_bad.mp hr).1,?_,?_,?_⟩
    · rw [hz]
      have hle := (Nat.pow_log_le_self 2 hx.ne').trans (Nat.le_mul_of_pos_left (x r) hd)
      rw [hlog] at hle
      exact_mod_cast hle
    · rw [hz,show r + (K+1) = K + (Nat.log 2 (x r)+1) by omega,pow_add]
      have hx' : (x r:ℚ) ≤ 2^(Nat.log 2 (x r)+1) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) (x r)).le
      exact mul_le_mul (le_trans (by exact_mod_cast hk) h₂) hx' (by positivity) (by positivity)
    · intro t
      obtain ⟨hc,hi,hj,hl,hu⟩ := ht t
      refine ⟨?_,hi.trans hKL,hj.trans hKL,?_,hu.trans hK⟩
      · dsimp [T]
        rw [← Int.cast_abs,← Nat.cast_natAbs]
        exact le_trans (by exact_mod_cast hc) hK
      · exact hl.trans (mul_le_mul_of_nonneg_right hK (ratio_pos ..).le)
  · intro r hr
    obtain ⟨_,_,ha,hb,_,_,_,he⟩ := h r hr
    dsimp [Table.u,T]
    push_cast
    simp only [neg_one_mul,sum_neg_distrib,sub_neg_eq_add]
    rw [he]
    exact vanish_ratio _ _ (ha.trans (Nat.mul_le_mul_right _ (Nat.le_succ K))) hb

theorem few_scales (ha : 0 < A) (hl : cutoff J (K+1) A ≤ L) :
    A*(bad J K L).card ≤ L := by
  obtain ⟨T,good,cong⟩ := build_table J K L
  exact modular_count ha hl good cong

end Bounds.Compression
