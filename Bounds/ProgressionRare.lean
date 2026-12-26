import Bounds.ProgressionTest

/-! Uniform lower-tail transfer on the separated scales. -/

noncomputable section
namespace Bounds.Progression
open Density Real Filter

variable {M R L T B h : ℕ} {t p c : ℝ}

theorem rare_at (hs : Separate M R) (hm : 100 ≤ M) (hr : T+h ≤ R)
    (hh : h ≤ M/20) (ht : 0 ≤ t) (hT : T ≤ 2^h)
    (hb : mass (2^h) (Price.Cut t p h) ≤ ((2:ℝ)^h+2^h)*exp (-c*h))
    (he : 40*((T:ℝ)+1)^3 ≤ exp (c/2*h)) (B : ℕ) :
    mass (2^M) (Bad t p B h T) ≤ (2:ℝ)^M*exp (-(c/2)*h) := by
  have hu := mass_bad (p:=p) hs hm hr hh ht hT B
  apply hu.trans
  have hl : (2:ℝ)^(M-h)*2^h = 2^M := pow_sub_mul_pow _ (by omega : h ≤ M)
  calc
    _ ≤ ((T:ℝ)+1)^3*(((2:ℝ)^h+2^h)*exp (-c*h)*(20*2^(M-h))) := by gcongr
    _ = 2^M*(40*((T:ℝ)+1)^3*exp (-c*h)) := by
      rw [←hl]
      ring
    _ ≤ 2^M*(exp (c/2*h)*exp (-c*h)) := by gcongr
    _ = _ := by rw [←exp_add,show c/2*h+-c*h = -(c/2)*h by ring]

theorem grow (hL : 0 < L) : Tendsto (fun M : ℕ => M/L) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (k*L)] with M hM
  exact (Nat.le_div_iff_mul_le hL).mpr hM

theorem block_size (h : 1 ≤ M/L) (hL : 0 < L) :
    (M:ℝ) ≤ 2*L*(↑(M/L:ℕ):ℝ) := by
  have hi := Nat.lt_mul_div_succ M hL
  have he : M ≤ 2*L*(M/L) := by
    apply hi.le.trans
    rw [show 2*L*(M/L) = L*(M/L+M/L) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  exact_mod_cast he

theorem eventually_buffer (C : ℕ) (hL : 0 < L) (hc : 0 < c) :
    ∀ᶠ M : ℕ in atTop, C*M ≤ 2^(M/L) ∧
      40*((↑(C*M:ℕ):ℝ)+1)^3 ≤ exp (c/2*(↑(M/L:ℕ):ℝ)) := by
  let D := 2*(C:ℝ)*L+1
  have hd : 0 < D := by unfold D; positivity
  have hu := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (grow hL)
  filter_upwards [(grow hL).eventually (eventually_ge_atTop 1),
    hu.eventually (poly_exp 1 hd (log_pos (by norm_num : (1:ℝ)<2))),
    hu.eventually (poly_exp 3 (by positivity : 0 < 40*D^3) (by positivity : 0 < c/2))]
    with M hh h₁ h₂
  have hl := block_size hh hL
  have hm : (1:ℝ) ≤ ↑(M/L:ℕ) := by exact_mod_cast hh
  have h : (C:ℝ)*M+1 ≤ D*(↑(M/L:ℕ):ℝ) := by
    unfold D
    linarith only [hm,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) C)]
  change D*(↑(M/L:ℕ):ℝ)^1 ≤ exp (log 2*(↑(M/L:ℕ):ℝ)) at h₁
  rw [pow_one,mul_comm (log 2),exp_nat_mul,exp_log (by norm_num)] at h₁
  constructor
  · exact_mod_cast (show (C:ℝ)*M ≤ 2^(M/L) by linarith only [h,h₁])
  push_cast
  apply le_trans _ h₂
  rw [mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by norm_num)

theorem rare (ht : 0 ≤ t) (hd : 0 < drift p) (hu : Price.Tail t p)
    (C : ℕ) (hL : 20 ≤ L) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ M : ℕ in atTop, Separate M ((C+1)*M) →
      ∀ B : ℕ, mass (2^M) (Bad t p B (M/L) (C*M)) ≤ (2:ℝ)^M*exp (-d*M) := by
  obtain ⟨c,hc,h⟩ := hu.cuts ht hd
  have hl : 0 < L := by omega
  refine ⟨c/(4*L),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 100,(grow hl).eventually (eventually_ge_atTop 1),
    eventually_buffer C hl hc,(grow hl).eventually h] with M hm h₀ hb hu hs B
  have h₁ : M/L ≤ M/20 := Nat.div_le_div_left hL (by decide)
  have h₂ : C*M + M/L ≤ (C+1)*M := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.div_le_self _ _) _
  have h₃ := hu (2^(M/L))
  rw [Nat.cast_pow,Nat.cast_ofNat] at h₃
  apply (rare_at hs hm h₂ h₁ ht hb.1 h₃ hb.2 B).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  have hh := block_size h₀ hl
  field_simp
  linarith only [hh]

end Bounds.Progression
