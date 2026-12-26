import Bounds.PrefixLower

/-! A finite test using bounded search, without the variational speed
or the noncomputable definition of the minimum in its implementation. -/
namespace Bounds.Prefix
open Density

def can (x E M T : ℕ) : Prop :=
  ∃ a z e, Trace x a M z e ∧ e ≤ E ∧ a+M+tau z ≤ T

def endOK : ℕ → ℕ → Bool
  | 0, x => x == 1
  | T+1, x => (x == 1) || endOK T (3*x+1) || (x%2 == 0 && endOK T (x/2))

def search : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, _, M => M == 0 && endOK 0 x
  | T+1, x, _, 0 => endOK (T+1) x
  | T+1, x, E, M+1 =>
    if x%2 = 0 then
      search T (x/2) E M || (E != 0 && search T (3*x+1) (E-1) (M+1))
    else search T (3*x+1) E (M+1)

variable {x E M T : ℕ}

theorem endOK_spec (hx : 0 < x) : endOK T x = true ↔ tau x ≤ T := by
  induction T generalizing x with
  | zero =>
    simp only [endOK,beq_iff_eq]
    constructor
    · rintro rfl
      exact tau_le (by decide) (show Steps 0 1 1 from rfl)
    intro h
    have p := tau_attained hx
    rw [Nat.eq_zero_of_le_zero h] at p
    exact p
  | succ T ih =>
    simp only [endOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ((h|h)|⟨h,q⟩)
      · subst x
        exact le_trans (tau_le hx (show Steps 0 1 1 from rfl)) (Nat.zero_le _)
      · have ht := (ih (by omega : 0 < 3*x+1)).mp h
        have p : Steps (tau (3*x+1)+1) x 1 :=
          ⟨_,⟨hx,.inl rfl⟩,tau_attained (by omega)⟩
        exact (tau_le hx p).trans (by omega)
      have ht := (ih (by omega : 0 < x/2)).mp q
      have p : Steps (tau (x/2)+1) x 1 :=
        ⟨_,⟨hx,.inr ⟨h,rfl⟩⟩,tau_attained (by omega)⟩
      exact (tau_le hx p).trans (by omega)
    intro h
    have p := tau_attained hx
    generalize tau x = n at h p
    cases n with
    | zero => exact .inl (.inl p)
    | succ n =>
      obtain ⟨y,⟨_,q⟩,p⟩ := p
      rcases q with rfl|⟨he,rfl⟩
      · exact .inl (.inr ((ih (by omega)).mpr ((tau_le (by omega) p).trans (by omega))))
      exact .inr ⟨he,(ih (by omega)).mpr ((tau_le (by omega) p).trans (by omega))⟩

theorem can_zero (hx : 0 < x) : can x E 0 T ↔ tau x ≤ T := by
  constructor
  · rintro ⟨a,z,e,q,_,ht⟩
    obtain ⟨i,j,p,hp⟩ := steps_runs (tau_attained (q.pos hx))
    obtain ⟨f,p⟩ := trace_of_runs p
    exact (tau_le hx ((q.append p).steps hx)).trans (by omega)
  exact fun ht => ⟨0,x,0,.nil _,by omega,by simpa using ht⟩

theorem can_step :
    can x E (M+1) (T+1) ↔
      (x%2=0 ∧ can (x/2) E M T) ∨
      ((x%2 ≠ 0 ∨ E ≠ 0) ∧ can (3*x+1) (E-(if x%2=0 then 1 else 0)) (M+1) T) := by
  constructor
  · rintro ⟨a,z,e,q,he,h⟩
    cases q with
    | up p => exact .inr ⟨by split at he <;> omega,_,_,_,p,by by_cases hx : x%2=0 <;> simp only [hx,↓reduceIte] at * <;> omega,by omega⟩
    | @down u a b y e p =>
      rw [Nat.mul_div_cancel_left _ (by decide : 0<2)]
      exact .inl ⟨by omega,_,_,_,p,he,by omega⟩
  rintro (⟨he,a,z,e,q,h,h'⟩|⟨he,a,z,e,q,h,h'⟩)
  · have p := q.down
    rw [show 2*(x/2)=x by omega] at p
    exact ⟨_,_,_,p,h,by omega⟩
  exact ⟨_,_,_,q.up,by by_cases hx : x%2=0 <;> simp only [hx,↓reduceIte] at * <;> omega,by omega⟩

theorem search_spec (hx : 0 < x) : search T x E M = true ↔ can x E M T := by
  induction T generalizing x E M with
  | zero =>
    cases M with
    | zero => simp [search,endOK_spec hx,can_zero hx]
    | succ M => simp [search,can]
  | succ T ih =>
    cases M with
    | zero => rw [search,endOK_spec hx,can_zero hx]
    | succ M =>
      rw [search,can_step]
      split
      · next h => simp [h,ih (show 0<x/2 by omega),ih (show 0<3*x+1 by omega)]
      · next h => simp [h,ih (show 0<3*x+1 by omega)]

end Bounds.Prefix
