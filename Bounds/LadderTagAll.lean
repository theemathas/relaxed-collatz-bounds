import Bounds.LadderTagSplit
import Bounds.LadderTrack

/-!
# A uniform bounded widening of the unconditional score law
-/

noncomputable section
namespace Bounds.Tag
open Real Density Finset Variable Filter Plan
open scoped Classical

def mass (N : ℕ) (F : Test) :=
  Density.mass N (fun i => F (i+1) (score 1 (i+1)))

def inc (F : Test) (x s : ℕ) := F x (1+s)

variable {P H : ℕ → Prop} {N L M W T : ℕ} {η : ℝ} {F : Test}

theorem halve (hf : Stable F) (hl : M≤L) (hu : L≤M+1) (hp : 0<L) :
    mass (L+M) F = mass M (inc F)+L*freq L 1 0 F := by
  have h₁ : (L:ℝ)*freq L 1 0 F =
      Density.mass L (fun i => F (2*i+1) (score 1 (2*i+1))) := by
    rw [freq,mul_div_cancel₀ _ (Nat.cast_pos (α:=ℝ) |>.mpr hp).ne']
    simp
  have h₂ (j : ℕ) :
      F (2*j+1+1) (score 1 (2*j+1+1)) ↔ inc F (j+1) (score 1 (j+1)) := by
    rw [show 2*j+1+1=2*(j+1) by omega,Track.even (by omega : 0<j+1)]
    have hh := hf (1+score 1 (j+1)) (2*(j+1))
    simpa only [show Prefix.ordinary (2*(j+1))=j+1 by simp [Prefix.ordinary],inc]
      using hh.symm
  rw [h₁]
  unfold mass
  simp only [mass_eq]
  rcases eq_or_lt_of_le hl with he|he
  · subst L
    rw [←two_mul,sum_even_odd,add_comm]
    simp only [h₂]
  rw [show L=M+1 by omega,show M+1+M=2*M+1 by omega,sum_range_succ,
    sum_even_odd,sum_range_succ _ M]
  simp only [h₂]
  ring

theorem shift_wide (N W : ℕ) (H : ℕ → Prop) :
    mass N (base (Wide W (fun s => H (1+s)))) ≤ mass N (inc (base (Wide W H))) := by
  apply mass_mono le_rfl
  rintro i _ ⟨j,hj,h₁,h₂⟩
  exact ⟨_,hj,by omega,by omega⟩

theorem total (he : 0<η) (ho : ∀ L : ℕ, T ≤ L →
    ∀ P : ℕ → Prop, Basin.Stable P → Compare P W L η)
    (hp : Basin.Stable P) (N : ℕ) (H : ℕ → Prop) :
    mass N (mark P H) ≤ Basin.density P*mass N (base (Wide W H))+N*η+2*T := by
  induction N using Nat.strong_induction_on generalizing H with
  | h N ih =>
    have h₀ := (Basin.bounds hp).1
    by_cases hn : N≤2*T
    · have hh : mass N (mark P H) ≤ N := mass_le ..
      have ht : (N:ℝ) ≤ 2*T := by exact_mod_cast hn
      linarith only [hh,ht,mul_nonneg (Nat.cast_nonneg N) he.le,
        mul_nonneg h₀ (show 0≤mass N (base (Wide W H)) from mass_nonneg ..)]
    let M := N/2
    let L := N-M
    have h₁ : M < N := by unfold M; omega
    have h₂ : N=L+M := by unfold L M; omega
    have h₃ : M≤L := by unfold L M; omega
    have h₄ : L≤M+1 := by unfold L M; omega
    have h₅ : 0<L := by omega
    have h₆ := ih M h₁ (fun s => H (1+s))
    change mass M (inc (mark P H)) ≤ _ at h₆
    have h₇ := mul_le_mul_of_nonneg_left (shift_wide M W H) h₀
    have h₈ := mul_le_mul_of_nonneg_left (ho L (by omega) _ hp H)
      (Nat.cast_nonneg (α:=ℝ) L)
    rw [h₂,halve (mark_ok hp H) h₃ h₄ h₅,halve (base_ok _) h₃ h₄ h₅,Nat.cast_add]
    linarith only [h₆,h₇,h₈]

theorem widen (he : 0<η) :
    ∃ W : ℕ, ∀ᶠ N : ℕ in atTop, ∀ P : ℕ → Prop,
      Basin.Stable P → ∀ H : ℕ → Prop,
        mass N (mark P H) ≤ Basin.density P*mass N (base (Wide W H))+N*η := by
  obtain ⟨W,hW⟩ := odd_wide (half_pos he)
  obtain ⟨T,hT⟩ := eventually_atTop.1 hW
  have hn : Tendsto (fun N : ℕ => N*(η/2)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (half_pos he)
  refine ⟨W,?_⟩
  filter_upwards [hn.eventually (eventually_ge_atTop (2*(T:ℝ)))] with N h P hp H
  change 2*(T:ℝ) ≤ N*(η/2) at h
  linarith only [h,total (half_pos he) hT hp N H]

#print axioms widen
end Bounds.Tag
