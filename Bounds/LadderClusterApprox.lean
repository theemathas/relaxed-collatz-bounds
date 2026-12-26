import Bounds.LadderClusterHeight

/-! A small value in one variable from a scalar pigeonhole. -/

namespace Bounds.Ratio
open Polynomial Finset

theorem cluster_approx {r : ℚ} {H d h : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 3)
    (hA : h+3*d+3 ≤ H*d) :
    ∃ A : ℤ[X], A ≠ 0 ∧ A.natDegree ≤ d ∧ Small A H ∧
      |eval r (rat A)| * 2^h ≤ 1 := by
  let V := Fin (d+1) → Fin (2^H)
  let f (v : V) := eval r (rat (Box.poly v)) * (2:ℚ)^h
  have h₀ : 0 ≤ r := by linarith
  have hf (v : V) : 0 ≤ f v := by
    unfold f
    rw [eval_eq_sum_range]
    apply mul_nonneg _ (by positivity)
    refine sum_nonneg fun i _ => ?_
    rw [coeff_rat,Box.coeff,Int.cast_natCast]
    positivity
  let M := H+3*d+h+1
  have hu (v : V) : f v < 2^M := by
    have he := (Box.small v).eval_le (Box.degree v) (show |r| ≤ 3 by
      rw [abs_of_nonneg h₀]; exact hr')
    apply (mul_le_mul_of_nonneg_right ((le_abs_self _).trans he)
      (by positivity : 0 ≤ (2:ℚ)^h)).trans_lt
    rw [←pow_add]
    exact pow_lt_pow_right₀ (by norm_num) (by unfold M; omega)
  let tab (v : V) : Fin (2^M) :=
    ⟨⌊f v⌋₊,(Nat.floor_lt (hf v)).mpr (by simpa using hu v)⟩
  have hc : Fintype.card (Fin (2^M)) < Fintype.card V := by
    unfold V
    simp only [Fintype.card_fun,Fintype.card_fin,←pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    rw [Nat.mul_succ]
    unfold M
    omega
  obtain ⟨v,w,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt tab hc
  obtain ⟨ha,hd,hA⟩ := Box.diff hn
  refine ⟨_,ha,hd,hA,?_⟩
  have he' : ⌊f v⌋₊ = ⌊f w⌋₊ := congrArg Fin.val he
  have hs : |f v-f w| ≤ 1 := by
    have hl := Nat.floor_le (hf v)
    have hu := Nat.lt_floor_add_one (f v)
    rw [he'] at hl hu
    rw [abs_le]
    constructor <;> linarith only [hl,hu,Nat.floor_le (hf w),Nat.lt_floor_add_one (f w)]
  unfold f at hs
  rw [← sub_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℚ)^h)] at hs
  rw [rat,Polynomial.map_sub,eval_sub]
  exact hs

end Bounds.Ratio
