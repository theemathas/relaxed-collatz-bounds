import Bounds.VariableMaximum

/-! Integer tilt 9b-16a. Each prefix to a first passage has bounded
affine error because every suffix contracts geometrically in its up
count. The tilt is strictly weaker than the saving b/2-a. -/

noncomputable section
namespace Bounds.Variable
open Density Aggregate Finset Real
open scoped Classical

variable {x a b y e u j z n : ℕ}

theorem contract (h : 16*a ≤ 9*b) : slope a b ≤ (15/16)^a := by
  have hh : (16/5:ℝ)^9 ≤ 2^16 := by norm_num
  have h₁ : ((16/5:ℝ)^a)^9 ≤ ((2:ℝ)^b)^9 := by
    rw [←pow_mul,←pow_mul,Nat.mul_comm a,Nat.mul_comm b,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hh _).trans
      (by rw [←pow_mul]; exact pow_le_pow_right₀ (by norm_num) h)
  have h₂ : (16/5:ℝ)^a ≤ 2^b := le_of_pow_le_pow_left₀ (by decide) (by positivity) h₁
  have h₃ : (3:ℝ)^a = (15/16)^a * (16/5)^a := by rw [←mul_pow]; norm_num
  rw [Density.slope,h₃,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

def Close (x a b y : ℕ) :=
  16*a ≤ 9*b ∧ (y:ℝ)+16*(15/16)^a ≤ slope a b*x+16

theorem Close.up (q : Close (3*x+1) a b y) (h : 16*(a+1) ≤ 9*b) :
    Close x (a+1) b y := by
  obtain ⟨h',q⟩ := q
  refine ⟨h,?_⟩
  rw [slope_up,pow_succ]
  push_cast at q
  linarith only [q,contract h']

theorem Close.down (q : Close x a b y) : Close (2*x) a (b+1) y := by
  obtain ⟨h,q⟩ := q
  refine ⟨by omega,?_⟩
  rw [slope_down]
  push_cast
  linarith only [q]

def Cross (x a b y e c d j : ℕ) :=
  ∃ u z f v n g, Trace x u j z f ∧ Trace z v n y g ∧
    a = u+v ∧ b = j+n ∧ e = f+g ∧ Close x u j z ∧
    c+16*u ≤ 9*j ∧ 9*j < d+16*u

variable {c d M : ℕ}

theorem Cross.up (q : Cross (3*x+1) a b y e (c+16) (d+16) j) :
    Cross x (a+1) b y (e + if x%2=0 then 1 else 0) c d j := by
  obtain ⟨u,z,f,v,n,g,h,h',ha,hb,he,hc,h₁,h₂⟩ := q
  exact ⟨_,_,_,_,_,_,h.up,h',by omega,hb,by omega,hc.up (by omega),by omega,by omega⟩

theorem Cross.down (q : Cross x a b y e c d j) :
    Cross (2*x) a (b+1) y e (c+9) (d+9) (j+1) := by
  obtain ⟨u,z,f,v,n,g,h,h',ha,hb,he,hc,h₁,h₂⟩ := q
  exact ⟨_,_,_,_,_,_,h.down,h',ha,by omega,he,hc.down,by omega,by omega⟩

theorem Cross.pos (q : Cross x a b y e c d j) (hc : 0 < c) : 0 < j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := q
  omega

theorem passages (p : Trace x a b y e) (hc : 0 < c) (h : 16*a+c+9*M ≤ 9*b) :
    ∃ S : Finset ℕ, S.card = M ∧ ∀ j ∈ S, Cross x a b y e c (c+9*M) j := by
  induction p generalizing c M with
  | nil => omega
  | @up x a b y e p ih =>
    obtain ⟨S,hS,hs⟩ := ih (c:=c+16) (M:=M) (by omega) (by omega)
    refine ⟨S,hS,fun j hj => Cross.up ?_⟩
    rw [show c+9*M+16 = c+16+9*M by omega]
    exact hs j hj
  | @down x a b y e p ih =>
    by_cases hh : 9 < c
    · obtain ⟨S,hS,hs⟩ := ih (c:=c-9) (M:=M) (by omega) (by omega)
      refine ⟨S.image (·+1),(card_image_of_injective _ (fun _ _ => Nat.succ.inj)).trans hS,?_⟩
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      have g := (hs i hi).down
      rwa [show c-9+9 = c by omega,show c-9+9*M+9 = c+9*M by omega] at g
    cases M with
    | zero => exact ⟨∅,rfl,by simp⟩
    | succ M =>
      obtain ⟨S,hS,hs⟩ := ih (c:=c) (M:=M) hc (by omega)
      have h₁ : 1 ∉ S.image (·+1) := by
        intro h₁
        obtain ⟨i,hi,he⟩ := mem_image.mp h₁
        have := (hs i hi).pos hc
        omega
      refine ⟨insert 1 (S.image (·+1)),?_,?_⟩
      · rw [card_insert_of_notMem h₁,card_image_of_injective _ (fun _ _ => Nat.succ.inj),hS]
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · have h₀ : Close x 0 0 x := ⟨by omega,by simp [slope_zero]⟩
        exact ⟨_,_,_,_,_,_,(Trace.nil x).down,p,by omega,by omega,by omega,
          h₀.down,by omega,by omega⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨u,z,f,v,n,g,h,h',ha,hb,he,hc,h₁,h₂⟩ := (hs i hi).down
      exact ⟨_,_,_,_,_,_,h,h',ha,hb,he,hc,by omega,by omega⟩

end Bounds.Variable
