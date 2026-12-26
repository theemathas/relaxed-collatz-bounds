import Bounds.LadderSinglePair

/-!
# Launching at a zero gap

On 28 modulo 32 the primary takes three ups through five halvings.
Two consecutive ups followed by five halvings spend one exception
and open a lead of one. On the other 31 classes the same five-bit
window is spent on the primary alone.
-/

noncomputable section
namespace Bounds.Single
open RelaxedCollatz Density Price Finset

theorem first_path : Stable 28 3 5 26 0 := by
  have h₀ : Stable 17 1 1 26 0 := ((Stable.nil 26).down).up (by decide)
  have h₁ : Stable 11 2 2 26 0 := (h₀.down).up (by decide)
  have h₂ : Stable 7 3 3 26 0 := (h₁.down).up (by decide)
  exact h₂.down.down

theorem second_path : Stable 28 2 5 8 1 := by
  have h₀ : Stable 256 0 5 8 0 := (Stable.nil 8).down.down.down.down.down
  have h₁ : Stable 85 1 5 8 0 := h₀.up (by decide)
  exact h₁.up (by decide)

def block (n i : ℕ) := avg n (fun j => bestOne (5+n) (i+2^5*j))

theorem block_launch (n : ℕ) :
    block n 28 ≤ 3+score n 1 26 8 9 := by
  unfold score
  rw [← avg_add]
  refine avg_mono n fun j => ?_
  have h := best_extend (first_path.lift j) n
  obtain ⟨z,q⟩ := ups_trace n (8+3^2*j)
  have h' := best_le_path ((second_path.lift j).append q) (by decide)
  unfold pair
  rw [← min_add_add_left]
  apply le_min
  · exact_mod_cast h
  have hd : (bestOne (5+n) (28+2^5*j):ℝ) ≤ 2+(ups n (8+9*j):ℝ) := by exact_mod_cast h'
  push_cast at hd ⊢
  linarith only [hd]

theorem block_continue (n i : ℕ) :
    block n i ≤ (ups 5 i:ℝ)+base n := by
  obtain ⟨y,p⟩ := ups_trace 5 i
  obtain ⟨a,z,e,q,ha,he,-⟩ := trim p
  rw [show e = 0 by omega] at q
  unfold base
  rw [← avg_odd _ (fun x => by rw [best_mod]) z (3^a) (by rw [three_pow_odd]; decide),
    ← avg_add]
  refine avg_mono n fun j => ?_
  exact_mod_cast (best_extend (q.lift j) n).trans (Nat.add_le_add_right ha _)

theorem launch (n : ℕ) :
    32*base (n+5) ≤ 80+31*base n+score n 1 26 8 9 := by
  have hi (i : ℕ) :
      block n i + (if i = 28 then base n else 0) ≤
        (ups 5 i:ℝ) + base n + (if i = 28 then score n 1 26 8 9 else 0) := by
    by_cases h : i=28
    · rw [h,if_pos rfl,if_pos rfl,show ups 5 28 = 3 by decide]
      push_cast
      linarith only [block_launch n]
    rw [if_neg h,if_neg h,add_zero,add_zero]
    exact block_continue n i
  have hs := sum_le_sum (s:=range (2^5)) (fun i _ => hi i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hs
  simp only [sum_ite_eq',mem_range,show 28 < (2:ℕ)^5 by decide,if_true] at hs
  have ho := ordinary_expectation 5 0 1 (by decide)
  simp only [zero_add,one_mul] at ho
  rw [ho] at hs
  have he : base (n+5) = avg 5 (block n) := by
    rw [add_comm n 5,base,avg_split]
    rfl
  rw [he,avg]
  norm_num at hs ⊢
  linarith only [hs]

end Bounds.Single
