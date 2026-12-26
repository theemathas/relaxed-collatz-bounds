import Bounds.TubeBlock
import Bounds.LadderTubeJensen

/-! Lower exponential counts inside a fixed width around arbitrary
profiles of increments between zero and the dyadic mean speed. -/
noncomputable section
namespace Bounds.Tube
open Density BasinMean Real Filter Finset

variable {i d m n x y k : ℕ} {e W ε : ℝ} {p : ℕ → ℝ}

def Curve (p : ℕ → ℝ) (W e : ℝ) (i d n x : ℕ) : Prop :=
  ∀ k ≤ n, |e + ((BasinMean.count i k d x:ℝ) - ∑ j ∈ range k, p j)| ≤ W

def Safe (p : ℕ → ℝ) := ∀ k, 0 ≤ p k ∧ p k ≤ μ

def value (p : ℕ → ℝ) (n : ℕ) (ε : ℝ) :=
  (∑ j ∈ range n, envelope (p j)) - n*ε

lemma value_add (p : ℕ → ℝ) (m n : ℕ) (ε : ℝ) :
    value p (m+n) ε = value p m ε + value (fun j => p (m+j)) n ε := by
  unfold value
  rw [sum_range_add]
  push_cast
  ring

lemma close (hp : Safe p) (he : -1 ≤ e) (he' : e ≤ 0) (hk : k ≤ m) :
    |e + ((BasinMean.count i k d x:ℝ) - ∑ j ∈ range k, p j)| ≤ m+1 := by
  obtain ⟨ha,hb,_⟩ := profile_sum p hp k
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (count_bound i k d x)
  have hm := Nat.cast_le (α:=ℝ) |>.mpr hk
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (BasinMean.count i k d x)]

lemma glue (hp : Safe p) (he : -1 ≤ e) (he' : e ≤ 0)
    {q : ℝ} (hq : ∑ j ∈ range m, p j = q*m)
    (hy : Curve (fun j => p (m+j)) (m+1) (e+delta q i d m x) (i+m) (d+2^i*x) n y) :
    Curve p (m+1) e i d (m+n) (x+2^m*y) := by
  intro k hk
  rcases le_total k m with hl|hl
  · exact close hp he he' hl
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hw := hy a (by omega)
  have ht := append 0 i d m a x y
  simp only [delta,zero_mul,sub_zero] at ht
  rw [sum_range_add,hq,ht]
  unfold delta at hw
  convert hw using 2
  ring

lemma concatenate (hε : 0 < ε) (hp : Safe p)
    (hm : 0 < m) (hb : ∀ q : ℝ, 0 ≤ q → q ≤ μ → Block q (envelope q - ε) m)
    (hd : d < 2^i) (he : -1 ≤ e) (he' : e ≤ 0) (n : ℕ) :
    (2:ℝ)^n*exp (value p n ε) ≤ mass (2^n) (Curve p (m+1) e i d n) := by
  induction n using Nat.strong_induction_on generalizing i d e p with
  | h n ih =>
    rcases lt_or_ge n m with hn|hn
    · have ht : ∀ x, Curve p (m+1) e i d n x :=
        fun x k hk => close hp he he' (hk.trans hn.le)
      have ha : exp (value p n ε) ≤ 1 := exp_le_one_iff.mpr
        (sub_nonpos.mpr ((profile_sum p hp n).2.2.trans (by positivity)))
      apply le_trans (mul_le_of_le_one_right (by positivity) ha)
      simp [mass_eq,ht]
    set s := n-m
    have hs : s < n := by omega
    have hn' : n = m+s := by omega
    obtain ⟨q,hq,hu,h₁,h₂⟩ := profile_avg p hp hm
    have hq' : value p m ε ≤ m*(envelope q - ε) := by unfold value; linarith only [h₂]
    have hx := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hq') (by positivity : 0 ≤ (2:ℝ)^m)).trans
      (hb q hq hu i d hd e he he')
    rw [hn',pow_add,value_add,exp_add,mul_mul_mul_comm]
    refine many (by positivity) hx ?_
    intro x hx' h
    have hv : Safe (fun j => p (m+j)) := fun j => hp (m+j)
    apply le_trans (ih s hs hv (grow hd hx') h.1 h.2)
    exact mass_mono le_rfl fun y _ hy => glue hp he he' h₁ hy

#print axioms concatenate
end Bounds.Tube
