import Bounds.SparsePackets
import Bounds.Inv

/-!
A reverse offset is naturally expressed using reciprocal powers. Tracking
coordinate-wise upper bounds on the exponents will let us reflect them
at the two final operation counts. The resulting forward expansion can
use the very same sparse arithmetic theorem as a forward descent.
-/

namespace Bounds.Sparse.Reverse
open RelaxedCollatz

/-- For a path x → y of ratio r the reverse displacement is y - x/r.
The budgets A,B bound the two exponents separately. -/
def Trace (s A B : ℕ) (d : ℚ) : Prop :=
  ∃ (c : Fin s → ℤ) (i j : Fin s → ℕ),
    (∀ t, (c t).natAbs ≤ cap ∧ i t ≤ A ∧ j t ≤ B ∧
      1 ≤ cap * ratio (i t) (j t) ∧ ratio (i t) (j t) ≤ cap) ∧
    ∑ t, (c t:ℚ) / ratio (i t) (j t) = d

namespace Trace

variable {s s' A B A' B' : ℕ} {d e : ℚ}

theorem zero (s A B : ℕ) : Trace s A B 0 := by
  have hk : (1:ℚ) ≤ cap := by linarith [cap_ge_q]
  exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => by simp [ratio_zero,hk],by simp⟩

theorem term (c : ℤ) (i j : ℕ) (hc : c.natAbs ≤ cap) (hi : i ≤ A) (hj : j ≤ B)
    (hl : 1 ≤ cap * ratio i j) (hu : ratio i j ≤ cap) :
    Trace 1 A B (c / ratio i j) :=
  ⟨fun _ => c, fun _ => i, fun _ => j, fun _ => ⟨hc,hi,hj,hl,hu⟩,Fin.sum_univ_one _⟩

theorem add (p : Trace s A B d) (q : Trace s' A B e) : Trace (s+s') A B (d+e) := by
  obtain ⟨c,i,j,hc,he⟩ := p
  obtain ⟨f,r,t,hf,hd⟩ := q
  refine ⟨Fin.append c f,Fin.append i r,Fin.append j t,?_,?_⟩
  · refine Fin.addCases ?_ ?_
    · intro u
      simp only [Fin.append_left]
      exact hc u
    · intro u
      simp only [Fin.append_right]
      exact hf u
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,he,hd]

theorem mono (p : Trace s A B d) (ha : A ≤ A') (hb : B ≤ B') : Trace s A' B' d := by
  obtain ⟨c,i,j,h,he⟩ := p
  refine ⟨c,i,j,?_,he⟩
  intro t
  obtain ⟨hc,hi,hj,h'⟩ := h t
  exact ⟨hc,hi.trans ha,hj.trans hb,h'⟩

theorem pad (p : Trace s A B d) (hs : s ≤ s') : Trace s' A B d := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hs
  simpa only [add_zero] using p.add (zero u A B)

/-- Reflect at (A,B). No term acquires a negative exponent. -/
theorem reflect (p : Trace s A B d) (hl : 1 ≤ cap * ratio A B) (hu : ratio A B ≤ 1) :
    Expansion s (cap*cap) (A+B) (ratio A B*d) := by
  obtain ⟨c,i,j,h,he⟩ := p
  have eq (t : Fin s) : ratio (A-i t) (B-j t)*ratio (i t) (j t) = ratio A B := by
    obtain ⟨_,hi,hj,_⟩ := h t
    rw [← ratio_append,Nat.sub_add_cancel hi,Nat.sub_add_cancel hj]
  refine ⟨c,fun t => A-i t,fun t => B-j t,?_,?_⟩
  · intro t
    dsimp only
    obtain ⟨hc,hi,hj,hlo,hup⟩ := h t
    have hp := (ratio_pos (A-i t) (B-j t)).le
    rw [Nat.cast_mul]
    refine ⟨hc.trans (Nat.le_mul_of_pos_left _ cap_pos),by omega,?_,?_⟩
    · apply hl.trans
      rw [← eq t,mul_assoc,mul_comm (cap:ℚ) (ratio (A-i t) (B-j t))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hup hp) (by positivity)
    · have hm := mul_le_mul_of_nonneg_left hlo hp
      rw [mul_one,mul_left_comm,eq t] at hm
      have h1 : (1:ℚ) ≤ cap := by linarith [cap_ge_q]
      exact hm.trans (mul_le_mul_of_nonneg_left (hu.trans h1) (by positivity))
  · rw [← he,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro t _
    rw [← eq t]
    have hpos := ratio_pos (i t) (j t)
    field_simp

end Trace

theorem small_signed {c : ℤ} (hl : 0 ≤ (c:ℚ)) (hu : (c:ℚ) ≤ cap) :
    c.natAbs ≤ cap := by
  suffices ((c.natAbs:ℕ):ℚ) ≤ cap by exact_mod_cast this
  rw [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg hl]
  exact hu

theorem ratio_shift (a b j : ℕ) : ratio a (b+j) = ratio a b * 2^j := by
  unfold ratio
  rw [pow_add]
  ring

theorem shifted_term {A B j : ℕ} (c : ℤ) (hc : c.natAbs ≤ cap)
    (hj : j ≤ 200) (lo : 1/2 ≤ ratio A B) (up : ratio A B ≤ 4) :
    Trace 1 A (B+j) (c / (ratio A B*2^j)) := by
  rw [← ratio_shift]
  have hp : (1:ℚ) ≤ 2^j := one_le_pow₀ (by norm_num)
  refine Trace.term _ _ _ hc le_rfl le_rfl ?_ ?_
  · rw [ratio_shift]
    have h := mul_le_mul lo hp (by norm_num) (ratio_pos A B).le
    linarith [mul_le_mul_of_nonneg_right cap_ge_q
      (mul_nonneg (ratio_pos A B).le (by positivity : (0:ℚ) ≤ 2^j))]
  · rw [ratio_shift]
    linarith [mul_le_mul_of_nonneg_right up (by positivity : (0:ℚ) ≤ 2^j),cap_dyad hj]

/-- The offset of a short word z → x contributes (2^j*x−3^i*z)/(r*2^j). -/
theorem Trace.step {A B s y x i j z : ℕ}
    (p : Trace s A B ((y:ℚ)-x/ratio A B))
    (lo : 1/2 ≤ ratio A B) (up : ratio A B ≤ 4)
    (hc : i+j ≤ 200) (hl : (z:ℚ) ≤ ratio i j*x)
    (hu : ratio i j*x-z ≤ 12/5*(1-ratio i j)) :
    Trace (s+1) (i+A) (j+B) ((y:ℚ)-z/ratio (i+A) (j+B)) := by
  let c : ℤ := 2^j*x - 3^i*z
  have eq : (c:ℚ) = 3^i*(ratio i j*x-z) := by
    unfold c ratio
    push_cast
    field_simp
  have h3 : (0:ℚ) ≤ 3^i := by positivity
  have bound : c.natAbs ≤ cap := by
    apply small_signed
    · rw [eq]
      exact mul_nonneg h3 (sub_nonneg.mpr hl)
    · rw [eq]
      have h : ratio i j*x-z ≤ 12/5 := by linarith [ratio_pos i j]
      linarith [mul_le_mul_of_nonneg_left h h3,cap_pow (show i ≤ 200 by omega)]
  have id : (y:ℚ)-z/ratio (i+A) (j+B) =
      ((y:ℚ)-x/ratio A B) + c/(ratio A B*2^j) := by
    rw [ratio_append,eq]
    unfold ratio
    field_simp
    ring
  rw [id]
  exact (p.mono (by omega) (by omega)).add
    ((shifted_term c bound (by omega : j ≤ 200) lo up).mono (by omega) (by omega))

/-- A dyadic shadow e at x contributes (2^j*e)/(r*2^j). The defining
Near equality implies the required integrality of the numerator. -/
theorem Trace.shadow {A B s y x j : ℕ} {e : ℚ}
    (p : Trace s A B ((y:ℚ)-x/ratio A B))
    (lo : 1/2 ≤ ratio A B) (up : ratio A B ≤ 4)
    (hj : j ≤ 200) (hl : 1/2 ≤ e) (hu : e ≤ 5/2) (h : Inverse.Near x j e 1) :
    Trace (s+1) A (B+j) ((y:ℚ)-(x-e)/ratio A B) := by
  obtain ⟨k,w,_,he⟩ := h
  let c : ℤ := 2^j*x - 3^k*w
  have eq : (c:ℚ) = 2^j*e := by
    unfold c
    push_cast
    unfold ratio at he
    field_simp at he
    linarith
  have h2 : (0:ℚ) ≤ 2^j := by positivity
  have bound : c.natAbs ≤ cap := by
    apply small_signed
    · rw [eq]
      exact mul_nonneg h2 (by linarith)
    · rw [eq]
      linarith [mul_le_mul_of_nonneg_left hu h2,cap_dyad hj]
  have id : (y:ℚ)-(x-e)/ratio A B =
      ((y:ℚ)-x/ratio A B) + c/(ratio A B*2^j) := by
    rw [eq]
    have hp := ratio_pos A B
    field_simp
    ring
  rw [id]
  exact (p.mono le_rfl (by omega)).add (shifted_term c bound hj lo up)

theorem empty (y : ℕ) : Trace 0 0 0 ((y:ℚ)-y/ratio 0 0) := by
  rw [ratio_zero,div_one,sub_self]
  exact Trace.zero _ _ _

end Bounds.Sparse.Reverse
