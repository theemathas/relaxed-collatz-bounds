import Bounds.LadderRuns

/-!
# Variance and congruent pairs

At a fixed modulus, the sum of squared deviations from the average
is an exact count of pairs with a correction term. Positive excess
can be charged to this variance with a rational Young inequality.
-/

namespace Bounds.Ladder
open Finset

/-- Sum over ordered pairs x < y in U. -/
def pairs (U : Finset ℕ) (f : ℕ → ℕ → ℚ) : ℚ :=
  ∑ x ∈ U, ∑ y ∈ U, if x < y then f x y else 0

theorem pairs_congr {U : Finset ℕ} {f g : ℕ → ℕ → ℚ}
    (h : ∀ x ∈ U, ∀ y ∈ U, x < y → f x y = g x y) :
    pairs U f = pairs U g := by
  unfold pairs
  refine sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => ?_))
  split
  · exact h x hx y hy ‹_›
  · rfl

theorem pairs_mono {U : Finset ℕ} {f g : ℕ → ℕ → ℚ}
    (h : ∀ x ∈ U, ∀ y ∈ U, x < y → f x y ≤ g x y) :
    pairs U f ≤ pairs U g := by
  unfold pairs
  refine sum_le_sum (fun x hx => sum_le_sum (fun y hy => ?_))
  split
  · exact h x hx y hy ‹_›
  · rfl

theorem pairs_add (U : Finset ℕ) (f g : ℕ → ℕ → ℚ) :
    pairs U (fun x y => f x y + g x y) = pairs U f + pairs U g := by
  simp only [pairs, ite_add_zero, sum_add_distrib]

theorem pairs_mul (U : Finset ℕ) (c : ℚ) (f : ℕ → ℕ → ℚ) :
    pairs U (fun x y => c * f x y) = c * pairs U f := by
  simp only [pairs, mul_sum, mul_ite, mul_zero]

theorem pairs_sum (U S : Finset ℕ) (f : ℕ → ℕ → ℕ → ℚ) :
    (∑ i ∈ S, pairs U (f i)) = pairs U (fun x y => ∑ i ∈ S, f i x y) := by
  unfold pairs
  rw [sum_comm]
  refine sum_congr rfl (fun x hx => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun y hy => ?_)
  split <;> simp_all

theorem pairs_indicator (U : Finset ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    pairs U (fun x y => if P x y then 1 else 0) =
      ∑ x ∈ U, ((U.filter (fun y => x < y ∧ P x y)).card : ℚ) := by
  simp [pairs, ← ite_and]

private theorem pairs_symm (U : Finset ℕ) {f : ℕ → ℕ → ℚ}
    (hs : ∀ x y, f x y = f y x) (hd : ∀ x, f x x = 1) :
    (∑ x ∈ U, ∑ y ∈ U, f x y) = U.card + 2*pairs U f := by
  have he : (∑ x ∈ U, ∑ y ∈ U, if y < x then f y x else 0) = pairs U f := by
    rw [sum_comm]
    rfl
  have h (x y : ℕ) : f x y = (if x = y then 1 else 0) +
      (if x < y then f x y else 0) + (if y < x then f y x else 0) := by
    rcases lt_trichotomy x y with h|h|h
    · simp [h,h.ne,not_lt_of_ge h.le]
    · simp [h,hd]
    · simp [h,h.ne',not_lt_of_ge h.le,hs x y]
  conv_lhs =>
    enter [2,x,2,y]
    rw [h]
  simp only [sum_add_distrib, he, two_mul, ← add_assoc]
  simp [pairs, sum_ite_eq]

theorem pairs_const (U : Finset ℕ) :
    2*pairs U (fun _ _ => 1) = (U.card:ℚ)^2 - U.card := by
  have h := pairs_symm U (f:=fun _ _ => (1:ℚ)) (by intros; rfl) (by intros; rfl)
  simp only [sum_const, nsmul_eq_mul] at h
  linarith

def variance (U : Finset ℕ) (p : ℕ) : ℚ :=
  ∑ a ∈ range p, ((res U p a:ℚ) - (U.card:ℚ)/p)^2

def matching (p x y : ℕ) : ℚ := if y%p = x%p then 1 else 0

theorem res_fibers (U : Finset ℕ) {p : ℕ} (hp : 0 < p) (f : ℕ → ℚ) :
    (∑ x ∈ U, f (x%p)) = ∑ a ∈ range p, (res U p a:ℚ) * f a := by
  rw [← sum_fiberwise_of_maps_to (g:=fun x => x%p) (t:=range p)
    (fun x _ => mem_range.mpr (Nat.mod_lt x hp))]
  refine sum_congr rfl (fun a ha => ?_)
  unfold res
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])

theorem variance_eq (U : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    variance U p = U.card + 2*pairs U (matching p) - (U.card:ℚ)^2/p := by
  have h₁ : (∑ a ∈ range p, (res U p a:ℚ)) = U.card := by
    simpa using (res_fibers U hp (fun _ => 1)).symm
  have h₂ : (∑ a ∈ range p, (res U p a:ℚ)^2) = U.card + 2*pairs U (matching p) := by
    rw [← pairs_symm U (f:=matching p) (by intros; simp [matching,eq_comm])
      (by intros; simp [matching])]
    simp only [sq]
    rw [← res_fibers U hp (fun a => res U p a)]
    simp [res,matching]
  unfold variance
  simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ← sum_mul,sum_const,nsmul_eq_mul,card_range,h₂,h₁]
  field_simp
  ring

private theorem excess_ineq (U : Finset ℕ) {p : ℕ} (hp : 0 < p) (a : ℕ) :
    ((↑(res U p a - 1 - U.card/p):ℚ))^2 ≤ ((res U p a:ℚ) - (U.card:ℚ)/p)^2 := by
  by_cases h : res U p a ≤ 1 + U.card/p
  · rw [show res U p a - 1 - U.card/p = 0 by omega, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  have hd : (U.card:ℚ)/p ≤ (U.card/p:ℕ) + (1:ℚ) := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ U.card hp).le
  have h' : (↑(res U p a - 1 - U.card/p):ℚ) ≤ (res U p a:ℚ) - U.card/p := by
    have : 0 ≤ U.card/p := Nat.zero_le _
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  exact pow_le_pow_left₀ (by positivity) h' _

theorem variance_charge {U : Finset ℕ} {n p : ℕ}
    (hU : U ⊆ range n) (hp : 0 < p) (hpn : p ≤ n) (C : ℚ) :
    2*C * (∑ x ∈ U, (excess U p x:ℚ)) ≤
      2*n*variance U p + C^2*U.card*(1/(p:ℚ)) := by
  have hy (x : ℕ) : 2*C * (excess U p x:ℚ) ≤
      p*(excess U p x:ℚ)^2 + C^2*(1/(p:ℚ)) := by
    have h : 0 < (p:ℚ) := by positivity
    apply le_of_mul_le_mul_left _ h
    field_simp
    linarith [sq_nonneg ((p:ℚ)*excess U p x-C)]
  rw [mul_sum]
  refine (sum_le_sum (fun x _ => hy x)).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, show
    (U.card:ℚ) * (C^2*(1/p)) = C^2 * U.card * (1/p) by ring]
  apply add_le_add_left
  unfold excess variance
  rw [res_fibers U hp (fun a => p*(↑(res U p a - 1 - U.card/p):ℚ)^2), mul_sum]
  apply sum_le_sum
  intro a _
  have h : (res U p a:ℚ)*p ≤ 2*n := by
    rw [mul_comm]
    exact_mod_cast (show p*res U p a ≤ 2*n by have := res_interval hU p a; omega)
  rw [← mul_assoc]
  exact mul_le_mul h (excess_ineq U hp a) (sq_nonneg _) (by positivity)

end Bounds.Ladder
