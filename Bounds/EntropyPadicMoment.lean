import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-! Pigeonholing binomial moments with bounded integer coefficients.
At the end of extrapolation the moments at zero separate distinct
exponents. -/

namespace Bounds.Entropy.Padic
open Finset

variable {ι : Type} [Fintype ι] {c z : ι → ℤ} {n : ι → ℕ}
    {S M D E F G C L m s : ℕ}

def form (c : ι → ℤ) (n : ι → ℕ) (z : ι → ℤ) (m s : ℕ) : ℤ :=
  ∑ i, c i * (n i).choose s * z i^m

private lemma choose_relation (n s : ℕ) :
    (n:ℤ) * n.choose s = s * (n.choose s:ℤ) + (s+1) * (n.choose (s+1):ℤ) := by
  have h := Nat.add_one_mul_choose_eq n s
  rw [Nat.choose_succ_succ'] at h
  have hh : ((n:ℤ)+1)*n.choose s =
      ((n.choose s:ℤ)+n.choose (s+1)) * (s+1) := by exact_mod_cast h
  linarith

omit [Fintype ι] in
private lemma separate (u : Finset ι) (hi : Function.Injective n)
    (h : ∀ s < u.card, (∑ i ∈ u, c i * (n i).choose s) = 0) :
    ∀ i ∈ u, c i = 0 := by
  classical
  induction u using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a u ha ih =>
    rw [card_insert_of_notMem ha] at h
    let d (i : ι) := ((n i:ℤ)-n a)*c i
    have hd : ∀ s < u.card, (∑ i ∈ u, d i * (n i).choose s) = 0 := by
      intro s hs
      have he (i : ι) : d i * (n i).choose s =
          ((s:ℤ)-n a) * (c i * (n i).choose s) +
          (s+1) * (c i * (n i).choose (s+1) : ℤ) := by
        have hh := congrArg (fun x : ℤ => c i*x) (choose_relation (n i) s)
        dsimp [d] at *
        linarith only [hh]
      calc
        _ = ∑ i ∈ insert a u, d i * (n i).choose s := by rw [sum_insert ha]; simp [d]
        _ = 0 := by
          simp only [he,sum_add_distrib,←mul_sum,h s (by omega),h (s+1) (by omega),
            mul_zero,add_zero]
    have hu (i : ι) (hiu : i ∈ u) : c i = 0 :=
      (mul_eq_zero.mp (ih hd i hiu)).resolve_left (sub_ne_zero.mpr <| by
        exact_mod_cast hi.ne (ne_of_mem_of_not_mem hiu ha))
    have hz := h 0 (by omega)
    rw [sum_insert ha,sum_eq_zero (fun i hi => by rw [hu i hi,zero_mul])] at hz
    simp at hz
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact hz
    · exact hu i hi

theorem nonzero_moment (hi : Function.Injective n) (hc : c ≠ 0) (z : ι → ℤ) :
    ∃ s < Fintype.card ι, form c n z 0 s ≠ 0 := by
  by_contra! h
  apply hc
  have hs : ∀ s < (univ : Finset ι).card, (∑ i, c i * (n i).choose s) = 0 := by
    simpa [form] using h
  exact funext fun i => separate _ hi hs i (mem_univ _)

lemma choose_bound {a : ℕ} (ha : a ≤ D*2^F) (s : ℕ) :
    a.choose s ≤ 2^D * (2^(F+1))^s := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos s)
  calc
    _ = a.descFactorial s := (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
    _ ≤ (D*2^F)^s :=
      (Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left ha _)
    _ ≤ ((D+s).descFactorial s)*(2^F)^s := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left
        (show D ≤ D+s+1-s by omega) s).trans (Nat.pow_sub_le_descFactorial ..))
    _ ≤ s.factorial * 2^(D+s)*(2^F)^s := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow ..))
    _ = _ := by rw [pow_add,pow_succ,mul_pow]; ac_rfl

theorem form_bound (hi : Fintype.card ι ≤ 2^L)
    (hc : ∀ i, (c i).natAbs ≤ 2^E) (hn : ∀ i, n i ≤ D*2^F)
    (hz : ∀ i, (z i).natAbs ≤ 2^G) (m s : ℕ) :
    |form c n z m s| ≤ (2:ℤ)^(L+(D+E+(F+1)*s+G*m)) := by
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ : ι, (2:ℤ)^(D+E+(F+1)*s+G*m) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_mul,abs_pow,← Int.natCast_natAbs,← Int.natCast_natAbs,
        ← Int.natCast_natAbs,Int.natAbs_natCast,pow_add,pow_add,pow_add,pow_mul,pow_mul]
      have hp := Nat.mul_le_mul (Nat.mul_le_mul (hc i)
        (choose_bound (hn i) s)) (Nat.pow_le_pow_left (hz i) m)
      rw [mul_left_comm _ (2^D), ← mul_assoc (2^D)] at hp
      exact_mod_cast hp
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul,pow_add _ L]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)

/-- A collision among the first `S` moments on each of `M` rows. -/
theorem small_moments (hi : Fintype.card ι ≤ 2^L)
    (hn : ∀ i, n i ≤ D*2^F) (hz : ∀ i, (z i).natAbs ≤ 2^G)
    (hsize : L+(D+E+(F+1)*S+G*M) ≤ C)
    (hcard : (C+2)*(M*S) < E * Fintype.card ι) :
    ∃ c : ι → ℤ, c ≠ 0 ∧ (∀ i, (c i).natAbs ≤ 2^E) ∧
      ∀ m < M, ∀ s < S, form c n z m s = 0 := by
  classical
  let V := ι → Fin (2^E)
  let w (x : V) (i : ι) := ((x i).val : ℤ)
  let I := Icc (-(2^C:ℤ)) (2^C:ℤ)
  have hv (x : V) (u : Fin M × Fin S) : form (w x) n z u.1.val u.2.val ∈ I := by
    have h : |form (w x) n z u.1.val u.2.val| ≤ (2:ℤ)^C :=
      (form_bound (c := w x) hi
        (fun i => by simp [w]) hn hz _ _).trans
        (pow_le_pow_right₀ (by decide) ((Nat.add_le_add_left
          (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left (F+1) u.2.isLt.le) _)
            (Nat.mul_le_mul_left G u.1.isLt.le)) _).trans hsize))
    exact mem_Icc.mpr (abs_le.mp h)
  let f (x : V) (u : Fin M × Fin S) : I := ⟨_,hv x u⟩
  have hI : I.card ≤ 2^(C+2) := by
    unfold I
    rw [Int.card_Icc,pow_add]
    have : (2:ℤ)^C = ((2^C:ℕ):ℤ) := by simp
    have hb : 0 < (2:ℕ)^C := by positivity
    norm_num
    omega
  have h : Fintype.card (Fin M × Fin S → I) < Fintype.card V := by
    unfold V
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,Fintype.card_prod]
    simp only [Fintype.card_fin]
    exact (Nat.pow_le_pow_left hI _).trans_lt (by
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) hcard)
  obtain ⟨x,y,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f h
  refine ⟨w x - w y, ?_, ?_, ?_⟩
  · intro hxy
    apply hne
    funext i
    exact Fin.ext (by exact_mod_cast (show ((x i).val:ℤ) = (y i).val from
      congrFun (sub_eq_zero.mp hxy) i))
  · intro i
    simp only [Pi.sub_apply,w]
    have := (x i).isLt
    have := (y i).isLt
    omega
  · intro m hm s hs
    simp only [form, Pi.sub_apply,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr (congrArg Subtype.val (congrFun heq (⟨m,hm⟩,⟨s,hs⟩)))

end Bounds.Entropy.Padic
