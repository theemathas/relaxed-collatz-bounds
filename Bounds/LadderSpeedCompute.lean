import Bounds.SpeedTest

/-!
# Exact finite computations for the minimum-up speed

All search budgets are explicit. A depth-first recursion tests
reachability through b halvings in at most k total operations.
No termination test of the unbounded Collatz problem occurs.
-/

namespace Bounds.Speed.Certificate
open Density RelaxedCollatz Finset

/-- Reach b halvings within k operations, with endpoint unrestricted. -/
def can : ℕ → ℕ → ℕ → Bool
  | 0,b,_ => decide (b = 0)
  | _+1,0,_ => true
  | k+1,b+1,x =>
    (decide (x%2 = 0) && can k b (x/2)) || can k (b+1) (3*x+1)

theorem can_iff (k b x : ℕ) : can k b x = true ↔ best b x+b ≤ k := by
  induction k generalizing b x with
  | zero =>
    simp only [can,decide_eq_true_eq]
    constructor
    · intro he; simp [he]
    · omega
  | succ k ih =>
    cases b with
    | zero => simp [can]
    | succ b =>
      simp only [can,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih]
      constructor
      · rintro (⟨he,h⟩|h)
        · obtain ⟨y,hy⟩ := best_run b (x/2)
          have hp : Runs x (best b (x/2)) (b+1) y := by
            convert Runs.down hy using 1
            omega
          have := best_le hp
          omega
        · obtain ⟨y,hy⟩ := best_run (b+1) (3*x+1)
          have := best_le (Runs.up hy)
          omega
      · intro h
        obtain ⟨y,hy⟩ := best_run (b+1) x
        generalize best (b+1) x = a at h hy
        cases hy with
        | up p =>
          right
          have := best_le p
          omega
        | down p =>
          left
          rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
          have := best_le p
          omega

/-- Count the failed up budgets below b. -/
def minimum (b x : ℕ) : ℕ :=
  ((range b).filter (fun a => can (a+b) b x = false)).card

theorem minimum_eq (b x : ℕ) : minimum b x = best b x := by
  have h : (range b).filter (fun a => can (a+b) b x = false) = range (best b x) := by
    ext a
    simp only [mem_filter,mem_range]
    have := best_bound b x
    have hc := can_iff (a+b) b x
    cases h : can (a+b) b x <;> simp [h] at hc ⊢ <;> omega
  rw [minimum,h,card_range]

/-- A candidate rational upper bound, with a positive number of halvings. -/
def upper (n : ℕ) : ℚ :=
  (∑ x ∈ range (2^(n+1)), minimum (n+1) x : ℕ) / (2:ℚ)^(n+1) / (n+1:ℚ)

theorem upper_eq (n : ℕ) :
    (upper n:ℝ) = mean (n+1)/(n+1:ℝ) := by
  unfold upper mean avg
  simp only [minimum_eq]
  push_cast
  rfl

theorem le_upper (n : ℕ) : μ ≤ (upper n:ℝ) := by
  rw [upper_eq]
  exact ciInf_le mean_bdd n

theorem upper_iff {p : ℝ} : μ < p ↔ ∃ n, (upper n:ℝ) < p := by
  simp only [upper_eq]
  exact ciInf_lt_iff mean_bdd

/-- Number of residues with a cheap endpoint at some horizon in [h,w]. -/
def census (c : ℚ) (h w : ℕ) : ℕ :=
  ((range (2^w)).filter (fun x => ∃ j ∈ Icc h w,
    (minimum j x:ℚ) ≤ (1/c)*j)).card

theorem census_eq (c : ℚ) (h w : ℕ) :
    (census c h w:ℝ) = mass (2^w) (Window (1/c) h w) := by
  unfold census mass
  congr 2
  ext x
  simp only [mem_filter,Window,mem_Icc,minimum_eq]
  refine and_congr_right fun _ => ?_
  apply exists_congr
  intro j
  rw [and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor <;> intro hu <;> exact_mod_cast hu

end Bounds.Speed.Certificate
