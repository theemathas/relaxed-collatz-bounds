import Bounds.AggregateShift
import Bounds.AggregateMiddle

/-! For each split time j and prefix exception count f the dyadic
average of the product is bounded by two moment estimates.
The child prices are reduced so that summing over f is inexpensive. -/

noncomputable section
namespace Bounds.Aggregate
open Density Real Finset
open scoped Classical

variable {t t₁ t₂ l w δ M N : ℝ} {b x j f : ℕ}

def pair (t₁ t₂ l w : ℝ) (b j f x : ℕ) :=
  let i := x%2^j
  let m := least w i j f
  payoff t₁ l w j i * payoff t₂ l (frac w i j m) (b-j) (fresh w i j m (x/2^j))

theorem pair_pos (t₁ t₂ l w : ℝ) (b j f x : ℕ) :
    0 < pair t₁ t₂ l w b j f x :=
  mul_pos (payoff_pos ..) (payoff_pos ..)

theorem avg_mono_lt {f g : ℕ → ℝ} (b : ℕ) (h : ∀ x < 2^b, f x ≤ g x) :
    avg b f ≤ avg b g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i hi => h i (mem_range.mp hi)) (by positivity)

theorem avg_pair (hw : 0 ≤ w) (hw' : w < 1) (hj : j ≤ b) (ht : 0 ≤ t₂)
    (L : Estimate j t₁ l M) (R : Estimate (b-j) t₂ l N) (f : ℕ) :
    avg b (pair t₁ t₂ l w b j f) ≤ exp (M+N) := by
  nth_rw 1 [show b = j+(b-j) by omega]
  rw [avg_split,exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (L w hw hw') (exp_pos N).le)
  rw [←avg_mul']
  apply avg_mono_lt
  intro i hi
  let m := least w i j f
  have hq := frac_nonneg hw i j m
  simp only [pair,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_left _ _ (show 0 < 2^j by positivity),Nat.div_eq_of_lt hi,zero_add]
  rw [avg_mul]
  apply mul_le_mul_of_nonneg_left _ (payoff_pos ..).le
  unfold fresh
  rw [avg_odd _ (payoff_mod ht hq l (b-j)) _ (3^m) (by rw [RelaxedCollatz.three_pow_odd]; decide)]
  exact R _ hq (frac_lt ..)

def weight (δ : ℝ) (f : ℕ) := exp (-δ*(f+1:ℝ))

theorem weight_pos (δ : ℝ) (f : ℕ) : 0 < weight δ f := exp_pos _

theorem cut_bound {a y n z e : ℕ}
    (hw : 0 ≤ w) (hj : j ≤ b) (ht : 0 ≤ t₁) (ht' : 0 ≤ t₂)
    (hl : 0 < l) (hd : 0 < δ) (hL : 2*δ ≤ l*(t-t₁)) (hR : 2*δ ≤ l*(t-t₂))
    (hs : Start w x a y) (he : 0 < e) (hn : n ≤ b)
    (hp : cost t w x b = a+(n:ℝ)+t*e)
    (hc : Cut (3^a*((x:ℝ)+w)) y n b z e j) :
    ∃ f ∈ range (b+1), payoff t l w b x ≤ weight δ f * pair t₁ t₂ l w b j f x := by
  obtain ⟨u,z',f,v,g,p,q,rfl,rfl,h₁,h₂⟩ := hc
  refine ⟨f,mem_range.mpr (by have := p.exceptions; omega),?_⟩
  have h := split_cost ht ht' hw hs p q h₁ h₂
  dsimp only at h
  unfold pair payoff weight
  dsimp only
  rw [←exp_add,←exp_add,exp_le_exp,hp,Nat.cast_sub hj]
  push_cast
  have hfg : (1:ℝ) ≤ (f:ℝ)+g := by exact_mod_cast (show 1 ≤ f+g from he)
  linarith only [mul_le_mul_of_nonneg_left h hl.le,
    mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg f),
    mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg g),
    mul_le_mul_of_nonneg_left hfg hd.le,mul_nonneg hd.le (Nat.cast_nonneg g)]

end Bounds.Aggregate
