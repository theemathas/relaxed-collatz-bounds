import Bounds.PriceCount
import Bounds.PriceTicks
import Bounds.SpeedTest
import Mathlib.Data.Nat.Cast.Order.Ring

/-! Control stretches of pure halvings using the two counters. -/
noncomputable section
namespace Bounds.Price
open Density Real Finset Filter
open Speed (Blank blank_mass blank_mod)
open scoped Classical

def Flat (t c : ℝ) (H i u v x : ℕ) : Prop :=
  ∃ r < H, ∃ s < H, Blank H (u*H+r) (i*H+ticks t c (u*H+r) (v*H+s)) x

theorem flat_of_pure {t c : ℝ} {x a z m H B : ℕ} {f g : ℕ → ℕ}
    (p : Marks t c x a z f g) (hH : 0 < H) (hm : m*H ≤ z) (ha : a ≤ B*m*H)
    (hp : m ≤ 2*((range m).filter (fun j => f (j*H+H)=f (j*H))).card) :
    Many B 2 m (Flat t c H) x := by
  have hb {k : ℕ → ℕ} (hk : ∀ i, k i ≤ a) (i : ℕ) : k (i*H)/H ≤ B*m :=
    (Nat.div_le_div_right ((hk _).trans ha)).trans (by rw [Nat.mul_div_cancel _ hH])
  refine ⟨fun i => f (i*H)/H,fun i => g (i*H)/H,
    fun _ _ h => Nat.div_le_div_right (p.mono (Nat.mul_le_mul_right _ h)),
    fun _ _ h => Nat.div_le_div_right (p.gm (Nat.mul_le_mul_right _ h)),
    hb p.le,hb (fun i => (p.gl i).trans (p.le i)),
    hp.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,f (i*H)%H,Nat.mod_lt _ hH,g (i*H)%H,Nat.mod_lt _ hH,?_⟩
  have h₁ : i*H+H ≤ z := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ (mem_range.mp hi)).trans hm
  obtain ⟨l,hl,hd⟩ := p.pure (i*H) H h₁ he
  have h₂ (a : ℕ) : a/H*H+a%H = a := by rw [mul_comm,add_comm,Nat.mod_add_div]
  rw [h₂,h₂]
  exact ⟨l,by omega,hd⟩

variable {t c : ℝ} {H C : ℕ}

private theorem flat_mod (ht : 0 ≤ t) (hc : 2 ≤ c) (hC : 2*c*(1+t) ≤ C) (i u v x : ℕ) :
    Flat t c H i u v (x % 2^(i*H+ticks t c (u*H) (v*H)+(C+1)*H)) ↔
      Flat t c H i u v x := by
  unfold Flat
  refine exists_congr fun r => and_congr_right fun hr => ?_
  refine exists_congr fun s => and_congr_right fun hs => ?_
  apply blank_mod
  have := ticks_extra ht hc hC (Nat.add_le_add_left hr.le (u*H))
    (Nat.add_le_add_left hs.le (v*H))
  rw [Nat.succ_mul]
  omega

private theorem flat_mass (ht : 0 ≤ t) (hc : 2 ≤ c) (hC : 2*c*(1+t) ≤ C)
    (i u v x : ℕ) {ε : ℝ} (hε : H*(H*(5*(1/(2:ℝ)^H))) ≤ ε) :
    mass (2^((C+1)*H)) (fun y => Flat t c H i u v
      (x+2^(i*H+ticks t c (u*H) (v*H))*y)) ≤ (2:ℝ)^((C+1)*H)*ε := by
  let z := fun y => x+2^(i*H+ticks t c (u*H) (v*H))*y
  let T := fun r s y => Blank H (u*H+r) (i*H+ticks t c (u*H+r) (v*H+s)) (z y)
  let R := 5*((2:ℝ)^((C+1)*H) * (1/2^H))
  refine (mass_bind (H:=H) (r:=H*R) (fun r y => ∃ s < H, T r s y)
    (fun _ _ h => h) ?_).trans ?_
  · intro r hr
    apply mass_bind (T r) (fun _ _ h => h)
    intro s hs
    apply blank_mass
    · exact Nat.add_le_add_left (ticks_mono ht hc (Nat.le_add_right ..) (Nat.le_add_right ..)) _
    have := ticks_extra ht hc hC (Nat.add_le_add_left hr.le (u*H))
      (Nat.add_le_add_left hs.le (v*H))
    rw [Nat.succ_mul]
    omega
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hε (by positivity))
    unfold R
    ring

private theorem flat_scale {ε : ℝ} (he : 0 < ε) :
    ∃ H : ℕ, 0 < H ∧ H*(H*(5*(1/(2:ℝ)^H))) ≤ ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (80/ε)
  have hk' : (0:ℝ) < k := (by positivity : (0:ℝ) < 80/ε).trans hk
  have hk₀ : 0 < k := by exact_mod_cast hk'
  refine ⟨4*k,by omega,?_⟩
  have h₂ : 2*(k:ℝ)^2+1 ≤ 2^(2*k) := by exact_mod_cast Nat.two_mul_sq_add_one_le_two_pow_two_mul k
  have h₃ : (k:ℝ)^3 ≤ 2^(4*k) := by
    rw [show 4*k = 2*k*2 by ring,pow_mul]
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk₀
    have h : (k:ℝ)^3 ≤ ((k:ℝ)^2)^2 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hk₁ (by decide)
    exact h.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) 2)
  rw [div_lt_iff₀ he] at hk
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h₃ he.le, mul_lt_mul_of_pos_left hk (pow_pos hk' 2)]

theorem flat_rare (ht : 0 ≤ t) (hc : 2 ≤ c) (B : ℕ) :
    ∃ H : ℕ, 0 < H ∧ ∃ u : ℝ, 0 < u ∧ ∀ m : ℕ, ∀ᶠ D : ℕ in atTop,
      mass (2^D) (Many B 2 m (Flat t c H)) ≤ (2:ℝ)^D * exp (-u*m) := by
  let C := ⌈2*c*(1+t)⌉₊
  have hC : 2*c*(1+t) ≤ C := Nat.le_ceil _
  obtain ⟨ε,q,he,hq,hr⟩ := many_rare B 2 (C+1) (by omega) (by omega)
  obtain ⟨H,hH,hε⟩ := flat_scale he
  refine ⟨H,hH,q,hq,fun m => ?_⟩
  filter_upwards [eventually_ge_atTop (m*H+ticks t c (B*m*H) (B*m*H)+(C+1)*H)] with D hd
  let lo := fun i u v => i*H+ticks t c (u*H) (v*H)
  apply hr m ((C+1)*H) D _ lo _ _ (flat_mod ht hc hC) (fun i u v x => flat_mass ht hc hC i u v x hε)
  · intro i hi u hu v hv
    exact (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ hi.le)
      (ticks_mono ht hc (Nat.mul_le_mul_right _ hu) (Nat.mul_le_mul_right _ hv))) _).trans hd
  · intro i j u v a b hij huv hab
    have h := Nat.mul_le_mul_right H hij
    rw [Nat.add_mul i] at h
    have := ticks_mono ht hc (Nat.mul_le_mul_right H huv) (Nat.mul_le_mul_right H hab)
    unfold lo
    omega

end Bounds.Price
