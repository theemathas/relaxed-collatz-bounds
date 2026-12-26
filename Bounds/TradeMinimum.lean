import Bounds.TradeGap

/-! Feasible exception caps and optimization over all traces. -/

namespace Bounds.Trade
open Density

variable {x y a b e E i j f : ℕ}

/-- The four minima refer to the same start, endpoint and exception cap.
The signed charge is compared here by moving negative terms across ≤. -/
def MinCharge (x y E a b e : ℕ) : Prop :=
  Trace x a b y e ∧ e ≤ E ∧
  ∀ i j f, Trace x i j y f → f ≤ E → 2*a+j ≤ 2*i+b

def MinLength (x y E a b e : ℕ) : Prop :=
  Trace x a b y e ∧ e ≤ E ∧
  ∀ i j f, Trace x i j y f → f ≤ E → a+b ≤ i+j

def Feasible (x y E : ℕ) : Prop := ∃ a b e, Trace x a b y e ∧ e ≤ E

open scoped Classical in
theorem choose_length {P : ℕ → ℕ → ℕ → Prop} (h : ∃ i j f, P i j f) :
    ∃ a b e, P a b e ∧ ∀ i j f, P i j f → a+b ≤ i+j := by
  have hex : ∃ n, ∃ i j f, P i j f ∧ i+j=n := by
    obtain ⟨i,j,f,p⟩ := h
    exact ⟨_,i,j,f,p,rfl⟩
  obtain ⟨i,j,f,p,he⟩ := Nat.find_spec hex
  exact ⟨_,_,_,p,fun a b e q => he.le.trans (Nat.find_min' hex ⟨a,b,e,q,rfl⟩)⟩

theorem min_length (h : Feasible x y E) : ∃ a b e, MinLength x y E a b e := by
  obtain ⟨a,b,e,⟨p,he⟩,m⟩ := choose_length (P:=fun i j f => Trace x i j y f ∧ f ≤ E) h
  exact ⟨a,b,e,p,he,fun i j f q hf => m i j f ⟨q,hf⟩⟩

theorem charge_floor (p : Trace x a b y e) (hx : 0 < x) : b ≤ 2*a+x := by
  have hy := p.pos hx
  have h : 2^(8*b+e) ≤ 2^(16*a+8*x) := by
    calc
      _ ≤ 2^(8*b+e) * y^8 := Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ _ := penalty p hx
      _ ≤ 2^(16*a) * (2^x)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 8)
      _ = _ := by rw [←pow_mul,mul_comm x,pow_add]
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  omega

open scoped Classical in
theorem min_charge (hx : 0 < x) (h : Feasible x y E) :
    ∃ a b e, MinCharge x y E a b e ∧ Efficient x a b y e := by
  have hex : ∃ n, ∃ i j f, Trace x i j y f ∧ f ≤ E ∧ 2*i+x-j=n := by
    obtain ⟨i,j,f,p,hf⟩ := h
    exact ⟨_,_,_,_,p,hf,rfl⟩
  have hs : ∃ i j f, MinCharge x y E i j f := by
    obtain ⟨a,b,e,p,he,hp⟩ := Nat.find_spec hex
    refine ⟨a,b,e,p,he,?_⟩
    intro i j f q hf
    have hh := Nat.find_min' hex (m:=2*i+x-j) ⟨i,j,f,q,hf,rfl⟩
    have := charge_floor q hx
    omega
  obtain ⟨a,b,e,hc,hl⟩ := choose_length hs
  refine ⟨a,b,e,hc,?_⟩
  intro i j f q hf hi hj hh
  apply hl i j f
  refine ⟨q,hf.trans hc.2.1,?_⟩
  intro u v k t hk
  have := hc.2.2 u v k t hk
  omega

theorem MinLength.efficient (p : MinLength x y E a b e) : Efficient x a b y e := by
  intro i j f q hf _ _ _
  exact p.2.2 i j f q (hf.trans p.2.1)

end Bounds.Trade
