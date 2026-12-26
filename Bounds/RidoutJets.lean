import Bounds.RidoutProject
import Mathlib.Data.Real.Archimedean

/-! A fixed degree variant of the index argument. We can predetermine
all degree ratios, with no dependence on the height of the input points.
The finite exceptional sets here can depend on the entire auxiliary
polynomial, which is why this argument proves an assertion along
unbounded scales. -/

noncomputable section
namespace Bounds.Ridout
open Finset
open scoped Classical

variable {I : Type}

theorem coordinates (s : Finset I) {ε : ℝ} (he : 0 < ε) (κ : Type) [Fintype κ] :
    ∃ d : I → ℕ, (∀ i, 0 < d i) ∧
    ∀ {V : Type} [Fintype V] (p : κ → V → ℚ) (v : V → I → ℕ)
      (w : I → ℕ → ℚ), (∀ u, ∀ i ∈ s, v u i ≤ d i) →
      ∃ S : Finset ℚ, ∀ x : I → ℚ, (∀ i ∈ s, x i ∉ S) →
      ∀ c : κ → ℚ, (∑ u, mix p c u * ∏ i ∈ s, w i (v u i)) ≠ 0 →
      ∃ j : I → ℕ, (∀ i ∈ s, (j i:ℝ) ≤ ε * d i) ∧
        (∑ u, mix p c u * ∏ i ∈ s, ((v u i:ℚ)^(j i) * x i^(v u i))) ≠ 0 := by
  induction s using Finset.induction_on generalizing κ with
  | empty =>
    refine ⟨fun _ => 1,fun _ => Nat.one_pos,?_⟩
    intro V inst p v w hv
    exact ⟨∅,fun x _ c h => ⟨0,by simp,by simpa using h⟩⟩
  | @insert a s ha ih =>
    obtain ⟨D,hD⟩ := exists_nat_gt ((Fintype.card κ:ℝ) / ε)
    have hD₀ : 0 < D := by
      exact Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hD)
    have hD₁ : (Fintype.card κ:ℝ) < ε*D := (div_lt_iff₀' he).mp hD
    obtain ⟨d,hd,hd'⟩ := ih (κ × Fin (D+1))
    let d' := Function.update d a D
    have eq (i) (hi : i ∈ s) : d' i = d i :=
      Function.update_of_ne (ne_of_mem_of_not_mem hi ha) _ _
    have eq₀ : d' a = D := Function.update_self ..
    refine ⟨d',fun i => ?_,?_⟩
    · by_cases hi : i = a
      · rwa [hi,eq₀]
      simpa [d',hi] using hd i
    intro V inst p v w hv
    let z : V → Fin (D+1) :=
      fun u => ⟨v u a, Nat.lt_succ_of_le (eq₀ ▸ hv u a (mem_insert_self ..))⟩
    obtain ⟨T,hT⟩ := hd' (rows p z) v w
      (fun u i hi => (hv u i (mem_insert_of_mem hi)).trans_eq (eq i hi))
    obtain ⟨U,hU⟩ := project p (fun u => v u a) (w a) (fun u => ∏ i ∈ s, w i (v u i))
    refine ⟨T ∪ U,?_⟩
    intro x hx c h
    simp_rw [prod_insert ha, ← mul_assoc] at h
    obtain ⟨l,hl,hl'⟩ := hU (x a)
      (fun h => hx a (mem_insert_self ..) (mem_union_right _ h)) c h
    let F := fun t : ℕ => (t:ℚ)^l * x a^t
    let b := fun i : κ × Fin (D+1) => c i.1 * F i.2.val
    have hb (u : V) : mix (rows p z) b u = mix p c u * F (v u a) := mix_rows p c z F u
    obtain ⟨j,hj,hj'⟩ := hT x
      (fun i hi h => hx i (mem_insert_of_mem hi) (mem_union_left _ h)) b
      (by simp_rw [hb]; exact hl')
    refine ⟨Function.update j a l,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · rw [Function.update_self,eq₀]
        exact (Nat.cast_lt.mpr hl).le.trans hD₁.le
      rw [eq _ hi, Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
      exact hj i hi
    · convert hj' using 1
      refine sum_congr rfl fun u _ => ?_
      rw [prod_insert ha,Function.update_self,hb,← mul_assoc (mix p c u)]
      apply congrArg (mix p c u * F (v u a) * ·)
      exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]

end Bounds.Ridout
