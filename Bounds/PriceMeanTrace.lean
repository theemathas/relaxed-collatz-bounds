import Bounds.PriceMeanDef

/-! The last consumed bit determines parity only up to the final
halving. Remove trailing ups before moving a trace to another input.
The resulting trace has the same number of exceptions on every lift. -/

namespace Bounds.Price
open Density

/-- Legality, both operation counts and the exact number of exceptions
persist when the low b bits are unchanged. -/
structure Stable (x a b y e : ℕ) : Prop where
  path : Trace x a b y e
  transfer : ∀ z, x ≡ z [MOD 2^b] → ∃ w,
    Trace z a b w e ∧ 3^a*x + 2^b*w = 3^a*z + 2^b*y

variable {x a b y e i : ℕ}

theorem Stable.nil (x : ℕ) : Stable x 0 0 x 0 :=
  ⟨.nil x,fun z _ => ⟨z,.nil z,by simp [add_comm]⟩⟩

theorem Stable.up (p : Stable (3*x+1) a b y e) (hb : 0 < b) :
    Stable x (a+1) b y (e + if x%2=0 then 1 else 0) := by
  refine ⟨.up p.path,?_⟩
  intro z hz
  have he : x%2 = z%2 := hz.of_dvd (dvd_pow_self _ hb.ne')
  obtain ⟨w,t,h⟩ := p.transfer _ ((hz.mul_left 3).add_right 1)
  rw [he]
  refine ⟨w,.up t,?_⟩
  rw [pow_succ]
  linarith only [h]

theorem Stable.down (p : Stable x a b y e) :
    Stable (2*x) a (b+1) y e := by
  refine ⟨.down p.path,?_⟩
  intro z hz
  have he : (2*x)%2 = z%2 := hz.of_dvd (dvd_pow_self _ (by omega))
  obtain ⟨z,rfl⟩ : 2 ∣ z := Nat.dvd_of_mod_eq_zero (by omega)
  rw [pow_succ'] at hz
  obtain ⟨w,t,h⟩ := p.transfer z (Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) hz)
  refine ⟨w,.down t,?_⟩
  rw [pow_succ']
  linarith only [h]

theorem Stable.lift (p : Stable x a b y e) (j : ℕ) :
    Trace (x+2^b*j) a b (y+3^a*j) e := by
  obtain ⟨w,t,h⟩ := p.transfer (x+2^b*j) (by simp [Nat.ModEq])
  have he : w = y+3^a*j := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^b)
    linarith only [h]
  rwa [←he]

theorem trim (p : Trace x a b y e) :
    ∃ u z f, Stable x u b z f ∧ u ≤ a ∧ f ≤ e ∧ (u = a → z = y ∧ f = e) := by
  induction p with
  | nil x => exact ⟨0,x,0,.nil x,le_rfl,le_rfl,by simp⟩
  | @up x a b y e p ih =>
    by_cases hb : b=0
    · subst b
      exact ⟨0,x,0,.nil x,by omega,by omega,by omega⟩
    obtain ⟨u,z,f,t,hu,hf,h⟩ := ih
    exact ⟨_,_,_,t.up (by omega),by omega,by omega,by omega⟩
  | down _ ih =>
    obtain ⟨u,z,f,t,hu,hf,h⟩ := ih
    exact ⟨_,_,_,t.down,hu,hf,h⟩

theorem cut (p : Trace x a b y e) (hi : i ≤ b) :
    ∃ u z f, Trace x u i z f ∧ u ≤ a ∧ f ≤ e := by
  induction p generalizing i with
  | nil x => exact ⟨0,x,0,by simpa [show i=0 by omega] using Trace.nil x,le_rfl,le_rfl⟩
  | up _ ih =>
    obtain ⟨u,z,f,t,hu,hf⟩ := ih hi
    exact ⟨_,_,_,.up t,by omega,by omega⟩
  | @down x a b y e p ih =>
    cases i with
    | zero => exact ⟨_,_,_,.nil _,by omega,by omega⟩
    | succ i =>
      obtain ⟨u,z,f,t,hu,hf⟩ := ih (show i ≤ b by omega)
      exact ⟨_,_,_,.down t,hu,hf⟩

end Bounds.Price
