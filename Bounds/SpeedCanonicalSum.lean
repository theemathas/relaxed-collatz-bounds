import Bounds.SpeedCanonicalPressure

/-! Charge one maximum code to each residue at a fixed halving horizon.
No minimizing word is assumed to have been chosen without foresight. -/

noncomputable section
namespace Bounds.SpeedCanonical
open Density Finset
open scoped Classical

variable {x y a b n w : ℕ} {d u : ℝ}

def represents (b x n w : ℕ) : Prop :=
  Good n w ∧ (code n w).a = best b x ∧ (code n w).b = b ∧
    2^b ∣ 3^(code n w).a*x+(code n w).c

theorem unique (hx : x < 2^b) (hy : y < 2^b)
    (m : represents b x n w) (k : represents b y n w) : x = y := by
  have h := (Nat.modEq_zero_iff_dvd.mpr m.2.2.2).trans
    (Nat.modEq_zero_iff_dvd.mpr k.2.2.2).symm
  have hc : (2^b).Coprime (3^(code n w).a) := (by decide : Nat.Coprime 2 3).pow _ _
  exact (Nat.ModEq.cancel_left_of_coprime hc
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) h)).eq_of_lt_of_lt hx hy

theorem selected (b x : ℕ) : ∃ w, represents b x (best b x+b) w := by
  obtain ⟨y,t⟩ := best_run b x
  obtain ⟨w,c,hw,hc,he⟩ := words t
  obtain ⟨v,hv,h⟩ := maximize hw
  refine ⟨v,hv,?_⟩
  rw [h,hc]
  exact ⟨rfl,rfl,y,he⟩

def pick (b x : ℕ) := (selected b x).choose

theorem pick_rep (h : best b x+b = n) : represents b x n (pick b x) := by
  subst n
  exact (selected b x).choose_spec

theorem pay (hd : 0 ≤ d) (hu : 0 ≤ u) (n b : ℕ) :
    (∑ x ∈ range (2^b) with best b x+b=n, d^b*u^best b x) ≤
      ∑ w ∈ range (2^n), massAt d u n w := by
  let S := (range (2^b)).filter (fun x => best b x+b=n)
  have hs (x : ℕ) (hx : x ∈ S) : x < 2^b ∧ represents b x n (pick b x) :=
    ⟨mem_range.mp (mem_filter.mp hx).1,pick_rep (mem_filter.mp hx).2⟩
  have hi : Set.InjOn (pick b) (↑S) := by
    intro x hx y hy he
    obtain ⟨h₁,m⟩ := hs x hx
    obtain ⟨h₂,k⟩ := hs y hy
    rw [he] at m
    exact unique h₁ h₂ m k
  have ht : S.image (pick b) ⊆ range (2^n) := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact mem_range.mpr (hs x hx).2.1.1
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht (f:=massAt d u n)
    (fun i _ _ => massAt_nonneg hd hu n i))
  rw [sum_image hi]
  apply le_of_eq
  apply sum_congr rfl
  intro x hx
  obtain ⟨_,g,ha,hb,_⟩ := hs x hx
  rw [massAt,if_pos g,weight,ha,hb]

theorem Pressure.cost (hp : Pressure d u) (hd : 0 ≤ d) (hu : 0 ≤ u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ℕ,
      (∑ x ∈ range (2^b), d^b*u^best b x) ≤ (2*b+1:ℝ)*K := by
  obtain ⟨K,hK,h⟩ := hp
  refine ⟨K,hK,fun b => ?_⟩
  have t := sum_le_sum (s:=range (2*b+1)) (fun n _ => (pay hd hu n b).trans (h n))
  simp only [sum_filter,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one] at t
  rw [sum_comm] at t
  refine le_trans ?_ t
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  have hb : best b x+b ∈ range (2*b+1) := mem_range.mpr (by have := best_bound b x; omega)
  rw [sum_ite_eq,if_pos hb]

end Bounds.SpeedCanonical
