import Bounds.LadderSingleChoice

/-!
# Comparing two ordinary steps at a positive lead

After the current parity decisions the remaining binary digits
still enter both affine states with odd coefficients. The two next
candidates need no independence assumption.
-/

noncomputable section
namespace Bounds.Single
open RelaxedCollatz Density Price Finset

variable {k x y s n : ℕ}

theorem pair_step (hk : 0 < k) (n x y : ℕ) :
    pair (n+1) k x y ≤ ((x%2:ℕ):ℝ) + pair n (gap k x y) (step x) (step y) := by
  unfold pair
  rw [← min_add_add_left]
  apply min_le_min
  · have h := best_extend (step_path x) n
    rw [add_comm 1 n] at h
    exact_mod_cast h
  have he : ((gap k x y):ℝ)+(y%2:ℕ)=k+((x%2:ℕ):ℝ) := by
    exact_mod_cast (show gap k x y + y%2 = k+x%2 by unfold gap; omega)
  rw [ups_step,Nat.cast_add]
  linarith only [he]

theorem avg_first (n : ℕ) (f : ℕ → ℝ) :
    avg (n+1) f = (avg n (fun i => f (2*i)) + avg n (fun i => f (2*i+1)))/2 := by
  rw [avg,avg,avg,pow_succ',sum_even_odd,pow_succ]
  ring

theorem avg_add (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    avg n (fun i => c + f i) = c + avg n f := by
  rw [avg,avg,sum_add_distrib,add_div]
  exact congrArg (· + _) (avg_const n c)

def branch (n k x y s : ℕ) :=
  score n (gap k x y) (step x) (step y) (3^(y%2)*s)

theorem pair_branch (hk : 0 < k) (n x y s i : ℕ) :
    pair (n+1) k (x+3^k*s*(2*i)) (y+s*(2*i)) ≤ ((x%2:ℕ):ℝ) +
      pair n (gap k x y) (step x + 3^(gap k x y)*(3^(y%2)*s)*i)
        (step y + 3^(y%2)*s*i) := by
  have hpow : 3^(x%2)*3^k = 3^(gap k x y)*3^(y%2) := by
    rw [←pow_add,←pow_add,show x%2+k = gap k x y+y%2 by unfold gap; omega]
  rw [show 3^k*s*(2*i) = 2*(3^k*s*i) by ring, show s*(2*i) = 2*(s*i) by ring]
  refine (pair_step hk n _ _).trans_eq ?_
  have hx : (x+2*(3^k*s*i))%2 = x%2 := by omega
  have hy : (y+2*(s*i))%2 = y%2 := by omega
  rw [hx,show gap k (x+2*(3^k*s*i)) (y+2*(s*i)) = gap k x y by unfold gap; rw [hx,hy],
    step_affine,step_affine,show 3^(x%2)*(3^k*s*i) = 3^(gap k x y)*(3^(y%2)*s)*i by
      rw [←mul_assoc,←mul_assoc,hpow]; ring,
    ← mul_assoc _ s i]

theorem score_branch (hk : 0 < k) (n x y s : ℕ) :
    avg n (fun i => pair (n+1) k (x+3^k*s*(2*i)) (y+s*(2*i))) ≤
      ((x%2:ℕ):ℝ) + branch n k x y s := by
  exact (avg_mono n (pair_branch hk n x y s)).trans_eq (avg_add ..)

theorem score_step (hk : 0 < k) (hs : s%2 ≠ 0) (n x y : ℕ) :
    2*score (n+1) k x y s ≤ 1 + branch n k x y s + branch n k (x+3^k*s) (y+s) s := by
  have h₀ := score_branch hk n x y s
  have h₁ := score_branch hk n (x+3^k*s) (y+s) s
  have he : (↑((x+3^k*s)%2):ℝ)+↑(x%2)=1 := by exact_mod_cast bit_pair x _ (odd_left k hs)
  unfold score
  rw [avg_first]
  simp_rw [show ∀ i : ℕ, x+3^k*s*(2*i+1) = x+3^k*s+3^k*s*(2*i) from fun i => by ring,
    show ∀ i : ℕ, y+s*(2*i+1)=y+s+s*(2*i) from fun i => by ring]
  linarith only [h₀,h₁,he]

end Bounds.Single
