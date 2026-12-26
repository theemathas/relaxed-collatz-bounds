import Bounds.LadderSinglePotential
import Bounds.BudgetPolicy

/-!
# Finite optimal choices with at most one exception

The primary candidate still has one optional exception.
The secondary candidate has spent the exception and leads by k ups.
Only the candidate finally selected contributes to the cost.
-/

noncomputable section
namespace Bounds.Single
open RelaxedCollatz Density Price Finset
open scoped Classical

variable {x y e n a b k s : ℕ}

theorem exists_one (n x : ℕ) : ∃ a, ∃ y e, Trace x a n y e ∧ e ≤ 1 := by
  obtain ⟨y,p⟩ := ups_trace n x
  exact ⟨_,_,_,p,by decide⟩

def bestOne (n x : ℕ) : ℕ := Nat.find (exists_one n x)

theorem best_witness (n x : ℕ) : ∃ y e, Trace x (bestOne n x) n y e ∧ e ≤ 1 :=
  Nat.find_spec (exists_one n x)

theorem best_le_path (p : Trace x a n y e) (h : e ≤ 1) : bestOne n x ≤ a :=
  Nat.find_min' (exists_one n x) ⟨_,_,p,h⟩

theorem best_le_ordinary (n x : ℕ) : bestOne n x ≤ ups n x := by
  obtain ⟨_,p⟩ := ups_trace n x
  exact best_le_path p (by decide)

theorem best_stable (n x : ℕ) : ∃ y e, Stable x (bestOne n x) n y e ∧ e ≤ 1 := by
  obtain ⟨_,_,p,h⟩ := best_witness n x
  obtain ⟨a,y,e,q,ha,he,-⟩ := trim p
  have he' := he.trans h
  rw [← le_antisymm ha (best_le_path q.path he')]
  exact ⟨_,_,q,he'⟩

theorem best_mod (n x : ℕ) : bestOne n (x%2^n) = bestOne n x := by
  suffices ∀ x y, x ≡ y [MOD 2^n] → bestOne n y ≤ bestOne n x by
    have h : x%2^n ≡ x [MOD 2^n] := Nat.mod_mod _ _
    exact le_antisymm (this _ _ h.symm) (this _ _ h)
  intro u v h
  obtain ⟨_,_,p,he⟩ := best_stable n u
  obtain ⟨_,q,-⟩ := p.transfer v h
  exact best_le_path q he

theorem best_policy (n : ℕ) :
    ∃ P : Budget.Policy n, (∀ x, P.a x = bestOne n x) ∧ (∀ x, P.e x ≤ 1) := by
  choose y e p he using best_stable n
  exact ⟨Budget.Policy.single p, fun x => best_mod n x, fun x => he (x%2^n)⟩

theorem best_extend (p : Trace x a b y 0) (n : ℕ) :
    bestOne (b+n) x ≤ a+bestOne n y := by
  obtain ⟨_,_,q,h⟩ := best_witness n y
  exact best_le_path (p.append q) (by omega)

theorem step_path (x : ℕ) : Trace x (x%2) 1 (step x) 0 := by
  have h := (Trace.nil (step x)).down
  rw [step_double] at h
  by_cases he : x%2 = 0
  · simp [he] at h
    rw [he]
    exact h
  rw [show x%2 = 1 by omega,pow_one] at h
  simpa [he,show x%2 = 1 by omega] using h.up

theorem ups_step (n x : ℕ) : ups (n+1) x = x%2 + ups n (step x) := by
  rw [ups]
  split
  · rename_i he
    rw [step_even he,he,zero_add]
  rename_i he
  rw [step_odd he,show x%2 = 1 by omega,add_comm]

def pair (n k x y : ℕ) : ℝ := min (bestOne n x:ℝ) ((ups n y:ℝ)-k)

def score (n k x y s : ℕ) : ℝ :=
  avg n (fun i => pair n k (x+3^k*s*i) (y+s*i))

def base (n : ℕ) : ℝ := avg n (fun x => bestOne n x)

theorem pair_start (n x : ℕ) : pair n 0 x x = bestOne n x := by
  unfold pair
  simp only [Nat.cast_zero,sub_zero]
  exact min_eq_left (Nat.cast_le.mpr (best_le_ordinary n x))

theorem score_start (n : ℕ) : score n 0 0 0 1 = base n := by
  simp [score,base,pair_start]

theorem score_zero (hs : s%2 ≠ 0) (n x y : ℕ) :
    score n 0 x y s ≤ base n := by
  unfold base
  rw [← avg_odd _ (fun z => by rw [best_mod]) x s hs]
  apply avg_mono
  intro i
  simp only [pow_zero,one_mul,pair]
  exact min_le_left ..

theorem score_final (hs : s%2 ≠ 0) (n k x y : ℕ) :
    score n k x y s ≤ (n:ℝ)/2-k := by
  unfold score
  apply (avg_mono (g:=fun i => (ups n (y+s*i):ℝ)-k) n (fun _ => min_le_right ..)).trans
  rw [avg,sum_sub_distrib,ordinary_expectation _ _ _ hs,sum_const,
    card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (by field_simp)

end Bounds.Single
