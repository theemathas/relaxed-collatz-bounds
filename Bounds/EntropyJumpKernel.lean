import Bounds.EntropyDual

/-! If a linear map takes generators to small integral vectors,
injectivity on short sums of those generators implies injectivity on
the entire span. The proof uses coordinate projections and counting. -/

noncomputable section
namespace Bounds.Entropy
open Finset Module
open scoped Classical

variable {ι : Type} {d h A : ℕ}

private lemma projection (V : Submodule ℚ (ι → ℚ)) [FiniteDimensional ℚ V]
    (hV : finrank ℚ V ≤ d) :
    ∃ E : Finset ι, E.card ≤ d ∧ ∀ x ∈ V, (∀ i ∈ E, x i = 0) → x = 0 := by
  induction d generalizing V with
  | zero =>
    have he : V = ⊥ := by
      by_contra hn
      have := Submodule.one_le_finrank_iff.mpr hn
      omega
    exact ⟨∅, by simp, fun x hx _ => by simpa [he] using hx⟩
  | succ d ih =>
    by_cases he : V = ⊥
    · exact ⟨∅, by simp, fun x hx _ => by simpa [he] using hx⟩
    obtain ⟨x,hx,hx'⟩ := V.ne_bot_iff.mp he
    obtain ⟨p,hp⟩ := Function.ne_iff.mp hx'
    let V' := V ⊓ LinearMap.ker (LinearMap.proj p)
    have hl : V' < V := lt_of_le_not_ge inf_le_left (fun h => hp (h hx).2)
    letI := Submodule.finiteDimensional_of_le hl.le
    have hr := Submodule.finrank_lt_finrank_of_lt hl
    obtain ⟨E,hE,hx⟩ := ih V' (by omega)
    refine ⟨insert p E, (card_insert_le _ _).trans (by omega), ?_⟩
    intro y hy hv
    exact hx y ⟨hy,hv p (mem_insert_self ..)⟩ fun i hi => hv i (mem_insert_of_mem hi)

private lemma box_bound {α : Type} [Fintype α]
    {V : Submodule ℚ (ι → ℚ)} [FiniteDimensional ℚ V] (hV : finrank ℚ V ≤ d)
    {b : α → ι → ℚ} (hb : ∀ a, b a ∈ V)
    (hh : ∀ a i, ∃ z : ℤ, b a i = z ∧ z.natAbs ≤ h)
    (hi : Function.Injective b) : Fintype.card α ≤ (2*h+1)^d := by
  obtain ⟨E, he, hp⟩ := projection V hV
  choose z hz hbound using hh
  let I := Icc (-(h:ℤ)) (h:ℤ)
  let f (a : α) (i : E) : I := ⟨z a i, mem_Icc.mpr (by
    have := hbound a i
    omega)⟩
  have hi' : Function.Injective f := by
    intro a b he
    apply hi
    apply sub_eq_zero.mp
    apply hp _ (V.sub_mem (hb a) (hb b))
    intro i h
    have ht : z a i = z b i := congrArg Subtype.val (congrFun he ⟨i,h⟩)
    rw [Pi.sub_apply, hz, hz, ht, sub_self]
  have hc : I.card = 2*h+1 := by
    unfold I
    rw [Int.card_Icc]
    omega
  have hc' := Fintype.card_le_of_injective f hi'
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hc] at hc'
  exact hc'.trans (Nat.pow_le_pow_right (by omega) he)

variable {M : Type} [AddCommGroup M] [Module ℚ M]

private lemma independent_subset {C : Set M} [FiniteDimensional ℚ (Submodule.span ℚ C)]
    (hd : finrank ℚ (Submodule.span ℚ C) = d) :
    ∃ b : Fin d → M, LinearIndependent ℚ b ∧ ∀ i, b i ∈ C := by
  obtain ⟨s,hs,he,hi⟩ := exists_linearIndependent ℚ C
  let V := Submodule.span ℚ C
  let g : s → V := fun a => ⟨a.val, Submodule.subset_span (hs a.property)⟩
  have hg : LinearIndependent ℚ g := LinearIndependent.of_comp V.subtype hi
  letI : Finite s := hg.finite
  letI := Fintype.ofFinite s
  have hc : Fintype.card s = d := by
    have h := finrank_span_eq_card hi
    rw [show Set.range (Subtype.val : s → M) = s by ext; simp, he, hd] at h
    exact h.symm
  let e := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨_, hi.comp e e.injective, fun i => hs (e i).property⟩

private lemma small_coord_sum {z : Fin d → ℤ} (hz : ∀ i, (z i).natAbs ≤ h)
    (a : Fin d → Fin A) : (∑ i, (a i).val * z i).natAbs ≤ d * (A*h) := by
  have h' : |∑ i, (a i).val * z i| ≤ ∑ _i : Fin d, (↑(A*h):ℤ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [← Int.natCast_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
    exact_mod_cast Nat.mul_le_mul (a i).isLt.le (hz i)
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, ← Int.natCast_natAbs] at h'
  exact_mod_cast h'

/-- A pigeonhole version of small integer kernel extraction. A linear
map integer-valued on generators can be tested on short combinations.
The coefficient budget `A` can be taken just above `(2*d*h+1)^d`. -/
theorem rank_from_short_tests {C : Set M} [FiniteDimensional ℚ (Submodule.span ℚ C)]
    (f : M →ₗ[ℚ] (ι → ℚ)) (hd : finrank ℚ (Submodule.span ℚ C) = d)
    (hA : (2*d*h+1)^d < A)
    (hsize : ∀ x ∈ C, ∀ i, ∃ z : ℤ, f x i = z ∧ z.natAbs ≤ h)
    (hshort : ∀ b : Fin d → M, (∀ i, b i ∈ C) →
      ∀ c : Fin d → ℤ, (∀ i, (c i).natAbs ≤ A) →
        f (∑ i, (c i:ℚ) • b i) = 0 → (∑ i, (c i:ℚ) • b i) = 0) :
    d ≤ finrank ℚ ((Submodule.span ℚ C).map f) := by
  obtain ⟨b, hb, hC⟩ := independent_subset hd
  let g (a : Fin d → Fin A) := f (∑ i, ((a i).val:ℚ) • b i)
  let V := (Submodule.span ℚ C).map f
  have hv (a) : g a ∈ V := by
    refine Submodule.mem_map.mpr ⟨_, ?_, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hC i))
  have hcoord (a : Fin d → Fin A) (k : ι) :
      ∃ z : ℤ, g a k = z ∧ z.natAbs ≤ d*(A*h) := by
    choose z hz hz' using fun i => hsize _ (hC i) k
    refine ⟨_, ?_, small_coord_sum hz' a⟩
    simp [g, map_sum, sum_apply, hz]
  have hi : Function.Injective g := by
    intro a a' he
    let c (i : Fin d) : ℤ := (a i).val - (a' i).val
    have hc (i : Fin d) : (c i).natAbs ≤ A := by
      unfold c
      have := (a i).isLt
      have := (a' i).isLt
      omega
    have hx : f (∑ i, (c i:ℚ) • b i) = 0 := by
      simp only [c, Int.cast_sub, Int.cast_natCast, sub_smul, sum_sub_distrib, map_sub]
      exact sub_eq_zero.mpr he
    have h := Fintype.linearIndependent_iff.mp hb _ (hshort b hC c hc hx)
    funext i
    have he' : c i = 0 := by exact_mod_cast h i
    exact Fin.ext (by unfold c at he'; omega)
  by_contra! hh
  have hp := box_bound (le_refl (finrank ℚ V)) hv hcoord hi
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hp
  have ha : 1 ≤ A := by omega
  let r := finrank ℚ V
  have hr : r < d := hh
  have hlt : (2 * (d*(A*h)) + 1)^r < A^d := by
    calc
      _ ≤ ((2*d*h+1)*A)^r := Nat.pow_le_pow_left (by nlinarith only [ha]) r
      _ = (2*d*h+1)^r * A^r := mul_pow _ _ _
      _ < A * A^r := Nat.mul_lt_mul_of_pos_right
        ((Nat.pow_le_pow_right (by omega) hr.le).trans_lt hA) (pow_pos ha r)
      _ ≤ A^d := by rw [← pow_succ']; exact Nat.pow_le_pow_right ha hr
  exact hlt.not_ge hp

end Bounds.Entropy
