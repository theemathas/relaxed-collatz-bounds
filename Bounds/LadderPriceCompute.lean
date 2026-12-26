import Bounds.PriceTest
import Bounds.PriceMean

/-!
# Exact rational computation on a finite horizon

Depth zero returns b, an upper bound supplied by the ordinary path.
The fallback need not itself be a cost. With 2b levels of recursion
the result is exact for every nonnegative price.
-/

namespace Bounds.Price.Certificate
open Density Finset

def candidate (t : ℚ) : ℕ → ℕ → ℕ → ℚ
  | 0,b,_ => b
  | _+1,0,_ => 0
  | k+1,b+1,x =>
    let u := 1 + t*(if x%2 = 0 then 1 else 0) + candidate t k (b+1) (3*x+1)
    if x%2 = 0 then min (candidate t k b (x/2)) u else u

def minimum (t : ℚ) (b x : ℕ) := candidate t (2*b) b x

variable {t : ℚ} {p : ℝ}

theorem candidate_upper (ht : 0 ≤ (t:ℝ)) (k b x : ℕ) :
    A t b x ≤ (candidate t k b x:ℝ) := by
  induction k generalizing b x with
  | zero => simpa [candidate] using A_bound t ht b x
  | succ k ih =>
    cases b with
    | zero => simp [candidate,A_zero _ ht]
    | succ b =>
      have h₁ : A t (b+1) x ≤ 1 + (t:ℝ)*(if x%2 = 0 then 1 else 0)
          + (candidate t k (b+1) (3*x+1):ℝ) := by
        have h := A_append t ht ((Trace.nil (3*x+1)).up (x:=x)) (b+1)
        simp only [Nat.zero_add,Nat.cast_one,Nat.cast_ite,Nat.cast_zero] at h
        exact h.trans (add_le_add le_rfl (ih _ _))
      by_cases hx : x%2=0
      · have h₂ := A_append t ht ((Trace.nil (x/2)).down) b
        rw [show 2*(x/2)=x by omega,add_comm 1 b] at h₂
        simp only [Nat.cast_zero,mul_zero,add_zero,zero_add] at h₂
        simpa [candidate,hx] using le_min (h₂.trans (ih _ _)) h₁
      simpa [candidate,hx] using h₁

theorem candidate_le (ht : 0 ≤ (t:ℝ)) {a b x y e k : ℕ} (w : Trace x a b y e)
    (h : a+b ≤ k) :
    (candidate t k b x:ℝ) ≤ a + (t:ℝ)*e := by
  induction w generalizing k with
  | nil => cases k <;> simp [candidate]
  | @up x a b y e w ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases b with
      | zero => simp only [candidate,Rat.cast_zero]; positivity
      | succ b =>
        have h₁ := ih (k:=k) (by omega)
        by_cases hx : x%2=0
        · simp only [candidate,if_pos hx,Rat.cast_min,Rat.cast_add,
            Rat.cast_mul,Rat.cast_one,Nat.cast_add,Nat.cast_one]
          apply min_le_of_right_le
          linarith only [h₁]
        simp only [candidate,if_neg hx,Rat.cast_add,Rat.cast_mul,Rat.cast_zero,Rat.cast_one,
          Nat.cast_add,Nat.cast_zero,Nat.cast_one]
        linarith only [h₁]
  | @down x a b y e w ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [candidate]
      simp only [Nat.mul_mod_right,if_true,Rat.cast_min,Nat.mul_div_cancel_left _ (by decide : 0<2)]
      exact min_le_of_left_le (ih (by omega))

theorem minimum_eq (ht : 0 ≤ (t:ℝ)) (b x : ℕ) : (minimum t b x:ℝ) = A t b x := by
  apply le_antisymm _ (candidate_upper ht ..)
  obtain ⟨a,y,e,p,hp⟩ := A_run t ht b x
  have ha : a ≤ b := Nat.cast_le (α:=ℝ) |>.mp
    ((le_add_of_nonneg_right (by positivity : 0 ≤ (t:ℝ)*e)).trans
      (hp.symm.trans_le (A_bound t ht b x)))
  rw [hp]
  exact candidate_le ht p (by omega)

def upper (t : ℚ) (n : ℕ) : ℚ :=
  (∑ x ∈ range (2^(n+1)), minimum t (n+1) x) / 2^(n+1) / (n+1:ℚ)

theorem upper_eq (ht : 0 ≤ (t:ℝ)) (n : ℕ) :
    (upper t n:ℝ) = mean t (n+1)/(n+1:ℝ) := by
  unfold upper mean avg
  push_cast
  simp only [minimum_eq ht]

theorem le_upper (ht : 0 ≤ (t:ℝ)) (n : ℕ) : μ t ≤ (upper t n:ℝ) := by
  rw [upper_eq ht]
  exact ciInf_le (mean_bdd t ht) n

theorem upper_iff (ht : 0 ≤ (t:ℝ)) :
    μ t < p ↔ ∃ n, (upper t n:ℝ) < p := by
  simp only [upper_eq ht]
  exact ciInf_lt_iff (mean_bdd t ht)

def census (t c : ℚ) (h w : ℕ) : ℕ :=
  ((range (2^w)).filter (fun x => ∃ j ∈ Icc h w, minimum t j x ≤ (1/c)*j)).card

theorem census_eq (ht : 0 ≤ (t:ℝ)) (c : ℚ) (h w : ℕ) :
    (census t c h w:ℝ) = mass (2^w) (Window t (1/c) h w) := by
  unfold census mass
  congr 2
  ext x
  simp only [mem_filter,Window,mem_Icc]
  refine and_congr_right fun _ => ?_
  apply exists_congr
  intro j
  rw [and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [←minimum_eq ht]
  constructor <;> intro hu <;> exact_mod_cast hu

end Bounds.Price.Certificate
