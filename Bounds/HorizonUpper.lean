import Bounds.HorizonLower
import Bounds.HorizonLift

/-! The predicted time is attained up to an arbitrarily small
linear error for almost all lifts. -/
noncomputable section
namespace Bounds.Horizon
open Real Density Prefix Filter

variable {d G B M A K i t : ℕ} {C ε : ℝ}

lemma shift {P Q : ℕ → Prop} (hi : i ≤ 2)
    (h : ∀ y, y < 2^M → 2^M ≤ 2*y → P y → Q (y-1+i)) :
    mass (2^M) (fun y => 2^M ≤ 2*y ∧ P y) ≤ mass (2^(M+1)) Q := by
  apply le_trans (b:=mass (2^(M+1)) Q*1) _ (by simp)
  apply mass_fibres (fun y x => y=x-1+i ∧ 0<x)
  · rintro x hx ⟨hl,hx'⟩
    have : 0 < 2^M := by positivity
    exact ⟨x-1+i,by rw [pow_succ]; omega,h x hx hl hx',rfl,by omega⟩
  intro y _
  apply le_trans (mass_width (d:=0) le_rfl ?_) (by simp)
  intro j k hj hk
  rw [add_zero,Nat.cast_le]
  omega

lemma uplift (hc : 0 < C) (h₁ : (C-speed)*coef K = ε/4) (he : 0 < ε)
    (hm : C*log 2+ε/4 ≤ ε/2*M)
    (hA : A ≤ K*M) (ht : 0 < t) (ht' : t ≤ 3^A)
    {y : ℕ} (hy : y < 2^(M+1))
    (hf : ¬ Failure C (ε/4) A t (M+1) y) :
    (tau (odd A t y):ℝ) ≤ speed*bits A M+ε*M := by
  have h := odd_height ht ht' hy
  unfold Failure at hf
  push_cast at h hf
  have hp := coef_pos K
  have h₂ : 0 ≤ C-speed := nonneg_of_mul_nonneg_left
    (show 0 ≤ (C-speed)*coef K by rw [h₁]; positivity) hp
  have h₃ := mul_le_mul_of_nonneg_left (bits_limit hA).2 h₂
  rw [←mul_assoc,h₁] at h₃
  unfold bits at *
  linarith only [not_lt.mp hf,h₃,hm,mul_le_mul_of_nonneg_left h hc.le]

theorem upper (K : ℕ) (he : 0 < ε) :
    ∃ R : ℕ, 20 ≤ R ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop,
      ∀ G B d, B+G ≤ K*M → d ≤ 2^B*3^G →
      mass (2^M) (fun y => 2^M ≤ 2*y ∧
        target G B d M + ε*M < tau (d+2^B*(3^G*y))) ≤
        (2:ℝ)^(M+1) * exp (-c*window R (M+1)) := by
  let C := speed+ε/4/coef K
  have hp := coef_pos K
  have hc : speed < C := lt_add_of_pos_right _ (by positivity)
  have h₁ : (C-speed)*coef K = ε/4 := by
    rw [show C-speed=ε/4/coef K by unfold C; ring,div_mul_cancel₀ _ hp.ne']
  obtain ⟨R,hR,c,hc',h⟩ := Prefix.upper K hc (show 0 < ε/4 by positivity)
  have h₂ := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (show 0 < ε/2 by positivity)
  refine ⟨R,hR,c,hc',?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h,h₂.eventually
    (eventually_ge_atTop (C*log 2+ε/4))] with M hM hm
  intro G B d hB hd
  obtain ⟨t,i,ht,ht',hi,hl⟩ := lift_estimate hd
  have ha : best B d+G ≤ K*M := by have := best_bound B d; omega
  apply le_trans _ (hM (best B d+G) t (ha.trans (Nat.mul_le_mul_left _ (by omega))) ht ht')
  apply shift hi
  intro y hy hl' hf
  by_contra hn
  have h₀ : 0 < 2^M := by positivity
  have h₃ := uplift (speed_pos.trans hc) h₁ he hm ha ht ht' (y:=y-1+i) (by rw [pow_succ]; omega) hn
  have h₄ := Nat.cast_le (α:=ℝ) |>.mpr (hl y (by omega))
  push_cast at h₄
  unfold target at hf
  linarith only [h₃,h₄,hf]

end Bounds.Horizon
