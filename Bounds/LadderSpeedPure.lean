import Bounds.SpeedTest
import Bounds.SpeedCount
import Bounds.SpeedRecordTight
import Mathlib.Data.Nat.Cast.Order.Ring

/-!
# Pure stretches in a sequence of tilted first passages

A group of H successive records with constant up-count detects
a run of H zero bits after an affine read and a bounded translation.
-/

noncomputable section
namespace Bounds.Speed
open Density Real Finset Filter
open scoped Classical

def Flat (c : ℝ) (H i u x : ℕ) : Prop :=
  ∃ r < H, Blank H (u*H+r) (mark c (i*H) (u*H+r)) x

theorem flat_of_pure {c : ℝ} {x a z m H B : ℕ} {f : ℕ → ℕ}
    (p : Marks c x a z f) (hH : 0 < H) (hm : m*H ≤ z) (ha : a ≤ B*m*H)
    (hp : m ≤ 2*((range m).filter (fun j => f (j*H+H)=f (j*H))).card) :
    Many B 2 m (Flat c H) x := by
  let g := fun i => f (i*H)/H
  have hg : Monotone g := fun _ _ h => Nat.div_le_div_right
    (p.mono (Nat.mul_le_mul_right _ h))
  have hg' (i : ℕ) : g i ≤ B*m :=
    (Nat.div_le_div_right ((p.le _).trans ha)).trans (by rw [Nat.mul_div_cancel _ hH])
  refine ⟨g,hg,hg',hp.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,f (i*H)%H,Nat.mod_lt _ hH,?_⟩
  have h₁ : i*H+H ≤ z := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ (mem_range.mp hi)).trans hm
  obtain ⟨l,hl,hd⟩ := p.pure (i*H) H h₁ he
  have h₂ : g i*H+f (i*H)%H=f (i*H) := by
    unfold g
    rw [mul_comm,add_comm,Nat.mod_add_div]
  rw [h₂]
  exact ⟨l,by omega,hd⟩

variable {c : ℝ} {H C r : ℕ}

theorem mark_upper_add (hc : 2 ≤ c) (hC : c ≤ C) (i a : ℕ) (hr : r ≤ H) :
    mark c i (a+r) ≤ mark c i a+C*H := by
  have h : c*((a+r:ℕ):ℝ) ≤ c*a+((C*H:ℕ):ℝ) := by
    push_cast
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul hC (by exact_mod_cast hr) (by positivity) (by positivity))
  have ht := Nat.ceil_mono h
  rw [Nat.ceil_add_natCast (mul_nonneg (by linarith : 0 ≤ c) (Nat.cast_nonneg a))] at ht
  unfold mark
  omega

private theorem flat_mod (hc : 2 ≤ c) (hC : c ≤ C) (i u x : ℕ) :
    Flat c H i u (x % 2^(mark c (i*H) (u*H)+(C+1)*H)) ↔ Flat c H i u x := by
  unfold Flat
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  apply blank_mod
  rw [Nat.succ_mul,← add_assoc]
  exact Nat.add_le_add_right (mark_upper_add hc hC _ _ hj.le) _

private theorem flat_mass (hc : 2 ≤ c) (hC : c ≤ C) (i u x : ℕ) {ε : ℝ}
    (hε : H*(5*(1/(2:ℝ)^H)) ≤ ε) :
    mass (2^((C+1)*H)) (fun y => Flat c H i u (x+2^(mark c (i*H) (u*H))*y)) ≤
      (2:ℝ)^((C+1)*H)*ε := by
  let z := fun y => x+2^(mark c (i*H) (u*H))*y
  let T := fun j y => Blank H (u*H+j) (mark c (i*H) (u*H+j)) (z y)
  refine (mass_bind (H:=H) (r:=5*((2:ℝ)^((C+1)*H) * (1/2^H))) T
    (fun _ _ h => h) ?_).trans ?_
  · intro j hj
    apply blank_mass
    · exact mark_mono hc le_rfl (Nat.le_add_right ..)
    · rw [Nat.succ_mul,← add_assoc]
      exact Nat.add_le_add_right (mark_upper_add hc hC _ _ hj.le) _
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hε (by positivity))
    ring

private theorem flat_scale {ε : ℝ} (he : 0 < ε) :
    ∃ H : ℕ, 0 < H ∧ H*(5*(1/(2:ℝ)^H)) ≤ ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (5/ε)
  have hk' : (0:ℝ) < k := (by positivity : (0:ℝ) < 5/ε).trans hk
  have hk₀ : 0 < k := by exact_mod_cast hk'
  refine ⟨2*k,by omega,?_⟩
  have h₂ : 2*(k:ℝ)^2+1 ≤ 2^(2*k) := by exact_mod_cast Nat.two_mul_sq_add_one_le_two_pow_two_mul k
  rw [div_lt_iff₀ he] at hk
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h₂ he.le, mul_lt_mul_of_pos_left hk hk',he]

/-- Exponential upper tail for the number of groups of pure records. -/
theorem flat_rare (c : ℝ) (hc : 2 ≤ c) (B : ℕ) :
    ∃ H : ℕ, 0 < H ∧ ∃ t : ℝ, 0 < t ∧ ∀ m : ℕ, ∀ᶠ D : ℕ in atTop,
      mass (2^D) (Many B 2 m (Flat c H)) ≤ (2:ℝ)^D * exp (-t*m) := by
  let C := ⌈c⌉₊
  have hC : c ≤ C := Nat.le_ceil c
  obtain ⟨ε,t,he,ht,hr⟩ := many_rare B 2 (C+1) (by omega) (by omega)
  obtain ⟨H,hH,hε⟩ := flat_scale he
  refine ⟨H,hH,t,ht,fun m => ?_⟩
  filter_upwards [eventually_ge_atTop (mark c (m*H) (B*m*H)+(C+1)*H)] with D hd
  let lo := fun i u => mark c (i*H) (u*H)
  apply hr m ((C+1)*H) D _ lo _ _ (flat_mod hc hC) (fun i u x => flat_mass hc hC i u x hε)
  · intro i hi u hu
    exact (Nat.add_le_add_right (mark_mono hc (Nat.mul_le_mul_right _ hi.le)
      (Nat.mul_le_mul_right _ hu)) _).trans hd
  · intro i j u v hij huv
    refine le_trans ?_ (mark_mono hc (Nat.mul_le_mul_right H hij) (Nat.mul_le_mul_right H huv))
    unfold lo mark
    rw [Nat.add_mul i]
    omega

end Bounds.Speed
