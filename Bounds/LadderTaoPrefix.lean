import Bounds.LadderTaoGlue
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Prefix injectivity and first moments

At fixed cardinality the parity word is determined by its integer
offset numerator. The expectation of the offset after l independent
bits equals l/4, giving a cheap truncation bound.
-/

namespace Bounds.Tao
open Finset

variable {w v : Word} {l j r b : ℕ}

private theorem split_one (w : Word) :
    w.card = (low 1 w).card + (highPart 1 w).card ∧
    value w = 3^(highPart 1 w).card*value (low 1 w) + 2*value (highPart 1 w) ∧
    (low 1 w = ∅ ∨ low 1 w = {0}) := by
  have hc := card_glue (low_subset 1 w) (highPart 1 w)
  have hv := value_glue (low_subset 1 w) (highPart 1 w)
  rw [glue_parts] at hc hv
  rw [pow_one] at hv
  refine ⟨hc,hv,?_⟩
  by_cases h : 0 ∈ w
  · right
    ext i
    simp only [low,mem_filter,mem_singleton]
    exact ⟨fun hi => by omega,fun e => by subst i;exact ⟨h,by decide⟩⟩
  left
  ext i
  simp only [low,mem_filter,notMem_empty,iff_false]
  exact fun hi => h ((show i=0 by omega) ▸ hi.1)

theorem value_inj (hw : w ⊆ range l) (hv : v ⊆ range l)
    (hc : w.card=v.card) (he : value w=value v) : w=v := by
  induction l generalizing w v with
  | zero => simp at hw hv;exact hw.trans hv.symm
  | succ l ih =>
    obtain ⟨h₁,h₂,h₃⟩ := split_one w
    obtain ⟨h₄,h₅,h₆⟩ := split_one v
    have eq : low 1 w = low 1 v := by
      have h₇ : value ∅ = 0 := by simp [value]
      have h₈ : value {0} = 1 := by simp [value,uprank]
      have odd (j : ℕ) : (3:ℕ)^j % 2 = 1 := by
        rw [Nat.pow_mod]
        norm_num
      rcases h₃ with h|h <;> rcases h₆ with g|g <;>
        first | exact h.trans g.symm |
          rw [h] at h₂; rw [g] at h₅
          simp only [h₇,h₈,mul_zero,zero_add,mul_one] at h₂ h₅
          have := odd (highPart 1 w).card
          have ho := odd (highPart 1 v).card
          omega
    rw [eq] at h₁ h₂
    have h₉ : (highPart 1 w).card=(highPart 1 v).card := by omega
    rw [h₉] at h₂
    rw [Nat.add_comm] at hw hv
    have h₁₀ := ih (high_subset hw) (high_subset hv) h₉ (by omega)
    calc
      _ = glue 1 (low 1 w) (highPart 1 w) := (glue_parts ..).symm
      _ = _ := by rw [eq,h₁₀,glue_parts]

theorem sum_value (l : ℕ) :
    ∑ w ∈ (range l).powerset, (value w:ℝ) ≤ l*(4:ℝ)^l := by
  induction l with
  | zero => simp [value]
  | succ l ih =>
    rw [range_add_one,sum_powerset_insert (notMem_range_self)]
    have h : ∑ v ∈ (range l).powerset, (value (insert l v):ℝ) =
        ∑ v ∈ (range l).powerset, ((2:ℝ)^l+3*value v) := by
      apply sum_congr rfl
      intro v hv
      exact_mod_cast value_succ (mem_powerset.mp hv)
    rw [h,sum_add_distrib,sum_const,card_powerset,card_range,nsmul_eq_mul,←mul_sum]
    push_cast
    rw [←mul_pow,show (2:ℝ)*2=4 by norm_num,pow_succ]
    linarith only [ih,show 0 ≤ (4:ℝ)^l by positivity]

theorem sum_growth (l : ℕ) (x : ℝ) :
    ∑ w ∈ (range l).powerset, x^w.card = (1+x)^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [range_add_one,sum_powerset_insert notMem_range_self]
    have h : ∑ v ∈ (range l).powerset, x^(insert l v).card =
        ∑ v ∈ (range l).powerset, x^v.card*x := by
      apply sum_congr rfl
      intro v hv
      rw [card_insert_of_notMem (fun hm => notMem_range_self (mem_powerset.mp hv hm)),pow_succ]
    rw [h,←sum_mul,ih,pow_succ]
    ring

end Bounds.Tao
