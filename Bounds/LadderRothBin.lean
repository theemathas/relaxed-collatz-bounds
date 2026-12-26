import Bounds.LadderRothPivot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! On r distinct multivariate exponent vectors, products of binomial
polynomials of coordinate orders below r span all rational functions. -/

noncomputable section
namespace Bounds.Roth
open Finset Module Submodule

variable {ι : Type} [Fintype ι] {r : ℕ}

def bin (m j : ι → ℕ) : ℚ :=
  ∏ i, (Nat.choose (m i) (j i):ℚ)

private theorem bin_step (x h : ℕ) :
    (x:ℚ) * x.choose h =
      h * (x.choose h:ℚ) + ((h:ℚ)+1) * x.choose (h+1) := by
  by_cases hh : h ≤ x
  · have he : (x.choose (h+1):ℚ) * (h+1) = (x.choose h:ℚ) * ((x:ℚ)-h) := by
      rw [←Nat.cast_sub hh]
      exact_mod_cast Nat.choose_succ_right_eq x h
    linarith
  simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hh),
    Nat.choose_eq_zero_of_lt (show x < h+1 by omega)]

private def step [DecidableEq ι] (j : ι → ℕ) (i : ι) : ι → ℕ :=
  fun t => if t=i then j i+1 else j t

private theorem bin_row [DecidableEq ι] (m j : ι → ℕ) (i : ι) :
    (m i:ℚ) * bin m j = j i * bin m j + ((j i:ℚ)+1)*bin m (step j i) := by
  let c (a : ι → ℕ) := ∏ k ∈ univ.erase i, (Nat.choose (m k) (a k):ℚ)
  have hc : c (step j i) = c j := by
    apply prod_congr rfl
    intro k hk
    simp [step,(mem_erase.mp hk).1]
  have hp (a) : bin m a = c a * Nat.choose (m i) (a i) :=
    (prod_erase_mul _ _ (mem_univ i)).symm
  rw [hp,hp,hc,mul_left_comm (m i:ℚ),bin_step]
  simp only [step,ite_true]
  ring

private def basic (u : Fin r → ι → ℕ) (l : ℕ) : Set (Fin r → ℚ) :=
  {f | ∃ j : ι → ℕ, (∀ i, j i ≤ l) ∧ f = (fun a => bin (u a) j)}

private def space (u : Fin r → ι → ℕ) (l : ℕ) := span ℚ (basic u l)

private theorem shift {u : Fin r → ι → ℕ} {l : ℕ} (i : ι)
    {f : Fin r → ℚ} (hf : f ∈ space u l) :
    (fun a => u a i * f a) ∈ space u (l+1) := by
  classical
  induction hf using span_induction with
  | mem g hg =>
    obtain ⟨j,hj,rfl⟩ := hg
    have hb : (fun a => bin (u a) j) ∈ space u (l+1) :=
      subset_span ⟨j,fun k => (hj k).trans (Nat.le_succ _),rfl⟩
    have hb' : (fun a => bin (u a) (step j i)) ∈ space u (l+1) := by
      refine subset_span ⟨step j i,?_,rfl⟩
      intro k
      by_cases h : k=i
      · simp [step,h,hj]
      · simp [step,h,(hj k).trans (Nat.le_succ _)]
    simp_rw [bin_row]
    exact (space u _).add_mem ((space u _).smul_mem (j i:ℚ) hb)
      ((space u _).smul_mem ((j i:ℚ)+1) hb')
  | zero => simp; exact zero_mem _
  | add g h _ _ hg hh =>
    simpa only [Pi.add_apply,mul_add] using (space u _).add_mem hg hh
  | smul c g _ hg =>
    have he : (fun a => (u a i:ℚ) * (c • g) a) =
        c • (fun a => (u a i:ℚ)*g a) := by
      ext a
      simp [mul_left_comm]
    rw [he]
    exact (space u _).smul_mem _ hg

private theorem separator {u : Fin r → ι → ℕ} (hu : Function.Injective u)
    (a : Fin r) (s : Finset (Fin r)) (hs : a ∉ s) :
    ∃ f ∈ space u s.card, f a ≠ 0 ∧ ∀ b ∈ s, f b = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1,subset_span ⟨fun _ => 0, by simp, by ext; simp [bin]⟩,one_ne_zero,by simp⟩
  | @insert b s hb ih =>
    have hne : u a ≠ u b := fun he => hs (mem_insert.mpr (Or.inl (hu he)))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    obtain ⟨f,hf,ha,hz⟩ := ih (fun he => hs (mem_insert_of_mem he))
    rw [card_insert_of_notMem hb]
    have hs' : f ∈ space u (s.card+1) := by
      refine span_mono ?_ hf
      rintro g ⟨j,hj,rfl⟩
      exact ⟨j,fun k => (hj k).trans (Nat.le_succ _),rfl⟩
    refine ⟨_, (space u _).sub_mem (shift i hf) ((space u _).smul_mem (u b i:ℚ) hs'), ?_, ?_⟩
    · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,←sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hi)) ha
    · intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · simp
      simp [hz t ht]

theorem bin_span {u : Fin r → ι → ℕ} (hu : Function.Injective u) :
    span ℚ (Set.range (fun j : ι → Fin r => fun a =>
      bin (u a) (fun i => (j i).val))) = ⊤ := by
  classical
  apply top_unique
  intro f _
  have hf (a : Fin r) :
      (fun b => if b=a then f b else 0) ∈ space u (r-1) := by
    obtain ⟨g,hg,ha,hz⟩ := separator hu a (univ.erase a) (notMem_erase _ _)
    rw [card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin] at hg
    have he : (fun b => if b=a then f b else 0) = (f a / g a) • g := by
      ext b
      by_cases hb : b=a
      · simp [hb,div_mul_cancel₀ _ ha]
      simp [hb,hz b (mem_erase.mpr ⟨hb,mem_univ _⟩)]
    rw [he]
    exact (space u _).smul_mem _ hg
  have hmem : f ∈ space u (r-1) := by
    have he : f = ∑ a : Fin r, (fun b => if b=a then f b else 0) := by
      ext b
      simp [sum_apply]
    rw [he]
    exact sum_mem (fun i _ => hf i)
  by_cases hr : r = 0
  · have he : f = 0 := funext fun i => False.elim (by have := i.isLt; omega)
    rw [he]
    exact zero_mem _
  refine span_mono ?_ hmem
  rintro _ ⟨j,hj,rfl⟩
  exact ⟨fun i => (⟨j i,by have := hj i; omega⟩ : Fin r),rfl⟩

end Bounds.Roth
