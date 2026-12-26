import Bounds.LadderVariablePath
import Bounds.LadderVariableFront
import Bounds.ProgressInterface
import Bounds.OrbitFinish

/-!
# Transfer a finite policy to a progression

An input residue modulo 2^b fixes every parity up to the b-th halving.
Discard trailing ups since their exception status could change under translation.
-/

noncomputable section
namespace Bounds.Cap
open Variable Density Real Finset
open scoped Classical

variable {x a b y e m u : ℕ}

theorem translate (p : Trace x a b y e) :
    ∃ i j f : ℕ, i ≤ a ∧ f ≤ e ∧ ∀ t : ℕ, Trace (x+2^b*t) i b (3^i*t+j) f := by
  induction p with
  | nil x =>
    exact ⟨0,x,0,le_rfl,le_rfl,fun t => by simpa [add_comm] using Trace.nil (x+t)⟩
  | @down x a b y e p ih =>
    obtain ⟨i,j,f,hi,hf,h⟩ := ih
    refine ⟨i,j,f,hi,hf,fun t => ?_⟩
    rw [show 2*x+2^(b+1)*t=2*(x+2^b*t) by ring]
    exact (h t).down
  | @up x a b y e p ih =>
    rcases b with _|b
    · exact ⟨0,x,0,Nat.zero_le _,Nat.zero_le _,fun t =>
        by simpa [add_comm] using Trace.nil (x+t)⟩
    obtain ⟨i,j,f,hi,hf,h⟩ := ih
    refine ⟨i+1,j,f+if x%2=0 then 1 else 0,Nat.succ_le_succ hi,
      Nat.add_le_add_right hf _,fun t => ?_⟩
    have h₁ : (x+2^(b+1)*t)%2=x%2 := by
      rw [pow_succ',mul_assoc]
      omega
    have p' := h (3*t)
    rw [show 3*x+1+2^(b+1)*(3*t)=3*(x+2^(b+1)*t)+1 by ring,
      show 3^i*(3*t)=3^(i+1)*t by ring] at p'
    simpa only [h₁] using p'.up

theorem offset (p : Trace x a b y e) : 2^(b+1)*y+2^b ≤ 3^a*(2*x+2^b) := by
  induction p with
  | nil => simp
  | @down x a b y e p ih =>
    calc
      _ = 2 * (2^(b+1)*y+2^b) := by ring
      _ ≤ 2 * (3^a*(2*x+2^b)) := Nat.mul_le_mul_left _ ih
      _ = 3^a*(2*(2*x)+2^(b+1)) := by ring
  | @up x a b y e p ih =>
    apply ih.trans
    rw [pow_succ,mul_assoc]
    have ht : 0 < 2^b := by positivity
    exact Nat.mul_le_mul_left _ (by omega)

theorem front (p : Variable.Front m u x) (hx : x < 2^(340*m^2*u)) :
    ∃ i j f : ℕ, (i:ℝ) ≤ ((340*m^2*u:ℕ):ℝ)/2-m*(u:ℝ)/8 ∧ j ≤ 2*3^i ∧ f ≤ u ∧
      ∀ t : ℕ, Trace (x+2^(340*m^2*u)*t) i (340*m^2*u) (3^i*t+j) f := by
  obtain ⟨a,y,e,h,he,ha⟩ := p
  obtain ⟨i,j,f,hi,hf,ht⟩ := translate h
  refine ⟨i,j,f,(Nat.cast_le.mpr hi).trans ha,?_,hf.trans he,ht⟩
  have hp := ht 0
  simp only [mul_zero,add_zero,zero_add] at hp
  let b := 340*m^2*u
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(b+1))
  calc
    _ ≤ 3^i*(2*x+2^b) := (Nat.le_add_right _ _).trans (offset hp)
    _ ≤ 3^i*(4*2^b) := Nat.mul_le_mul_left _ (by change x < 2^b at hx; omega)
    _ = 2^(b+1)*(2*3^i) := by ring

theorem rectangles (W M : ℕ) (P : ℕ → Prop) :
    mass (W*M) P = ∑ x ∈ range W, mass M (fun t => P (x+W*t)) := by
  simp only [mass_eq]
  rw [sum_comm]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    simp only [Nat.add_comm (W*M)]

#print axioms front
end Bounds.Cap
