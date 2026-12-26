import Bounds.CouplingBasic

/-! At equal slopes a prescribed string of at most three low bits
can reduce every positive displacement, keeping the counts equal.
The two starting integers need not be themselves small. -/
noncomputable section
namespace Bounds.Coupling
open Density Finset

variable {x y d s : ℕ}

theorem residue {r j : ℕ} (x : ℕ) (hs : s%2 ≠ 0) (hr : r < 2^j) :
    ∃ i < 2^j, (x+s*i)%2^j = r := by
  by_contra! h
  let f (i : ℕ) : ℝ := if i%2^j = r then 1 else 0
  have hf : ∀ z, f (z%2^j) = f z := by intro z; simp [f]
  have h₀ : ∑ i ∈ range (2^j), f (x+s*i) = 0 :=
    sum_eq_zero (fun i hi => if_neg (h i (mem_range.mp hi)))
  rw [sum_odd f hf x s hs] at h₀
  have h₁ := single_le_sum (f:=f) (fun z _ => show (0:ℝ) ≤ f z by unfold f;split <;> norm_num)
    (mem_range.mpr hr)
  rw [h₀] at h₁
  norm_num [f,Nat.mod_eq_of_lt hr] at h₁

private theorem ev (h : x%2 = 0) : move x = x/2 := by simp [move,h]
private theorem od (h : x%2 = 1) : move x = (3*x+1)/2 := by simp [move,h]

private theorem two₁ (h : x%4 = 1) :
    ups 2 x = 1 ∧ after 2 x = (3*x+1)/4 := by
  have h₁ : x%2 = 1 := by omega
  rw [ups_next,ups_next,ups,after,after,after,od h₁,ev (by omega)]
  omega

private theorem two₂ (h : x%4 = 2) :
    ups 2 x = 1 ∧ after 2 x = (3*x+2)/4 := by
  have h₁ : x%2 = 0 := by omega
  rw [ups_next,ups_next,ups,after,after,after,ev h₁,od (by omega)]
  omega

private theorem one (h : x%8 = 4) :
    ups 3 x = ups 3 (x+1) ∧ after 3 x = after 3 (x+1) := by
  have hx : x%2=0 := by omega
  have hy : (x+1)%2=1 := by omega
  have h₂ := two₂ (show x/2%4=2 by omega)
  have hh (v : ℕ) : after 3 v = after 2 (move v) := rfl
  rw [ups_next,ups_next 2 (x+1),hh,hh,ev hx,od hy,h₂.1,h₂.2]
  rw [ups_next,ups_next,ups,after,after,after,ev (by omega),ev (by omega)]
  omega

theorem shrink (h : x < y) (hs : s%2 ≠ 0) :
    ∃ j i : ℕ, 1 ≤ j ∧ j ≤ 3 ∧ i < 2^j ∧
      ups j (x+s*i) = ups j (y+s*i) ∧
      after j (x+s*i) ≤ after j (y+s*i) ∧
      after j (y+s*i)-after j (x+s*i) < y-x := by
  by_cases h₀ : y = x+1
  · obtain ⟨i,hi,he⟩ := residue (j:=3) x hs (by decide : 4 < 2^3)
    obtain ⟨h₁,h₂⟩ := one he
    refine ⟨3,i,by omega,le_rfl,hi,?_⟩
    rw [show y+s*i=x+s*i+1 by omega,h₁,h₂]
    omega
  by_cases h₁ : (y-x)%2=0
  · obtain ⟨i,hi,he⟩ := residue (j:=1) x hs (by decide : 0 < 2^1)
    change (x+s*i)%2 = 0 at he
    refine ⟨1,i,le_rfl,by omega,hi,?_⟩
    have hy : (y+s*i)%2=0 := by omega
    have hv (v : ℕ) (h : v%2=0) : ups 1 v=0 ∧ 2*after 1 v=v := by
      rw [ups_next,ups,after,after,ev h]
      omega
    obtain ⟨q₁,q₂⟩ := hv _ he
    obtain ⟨q₃,q₄⟩ := hv _ hy
    exact ⟨q₁.trans q₃.symm,by omega,by omega⟩
  by_cases h₂ : (y-x)%4=1
  · obtain ⟨i,hi,he⟩ := residue (j:=2) x hs (by decide : 1 < 2^2)
    change (x+s*i)%4 = 1 at he
    obtain ⟨h₃,h₄⟩ := two₁ he
    obtain ⟨h₅,h₆⟩ := two₂ (show (y+s*i)%4=2 by omega)
    exact ⟨2,i,by omega,by omega,hi,by omega,by omega,by omega⟩
  obtain ⟨i,hi,he⟩ := residue (j:=2) x hs (by decide : 2 < 2^2)
  change (x+s*i)%4 = 2 at he
  obtain ⟨h₃,h₄⟩ := two₂ he
  obtain ⟨h₅,h₆⟩ := two₁ (show (y+s*i)%4=1 by omega)
  exact ⟨2,i,by omega,by omega,hi,by omega,by omega,by omega⟩

end Bounds.Coupling
