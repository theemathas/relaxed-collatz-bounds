import Bounds.PrefixLower

/-! Lift a fixed solution to a common prefix using the ordinary loop
at one. Its tail is a progression with a power-of-three step. -/
noncomputable section
namespace Bounds.Prefix
open Real Density Trade Filter
open Price (Stable)

variable {d E a b z e i j f M : ℕ} {C : ℝ}

private theorem stable_append (q : Trace d a b z e) {y : ℕ}
    (p : Stable z i j y f) (hj : 0 < j) :
    Stable d (a+i) (b+j) y (e+f) := by
  induction q with
  | nil => simpa using p
  | up _ ih =>
    rw [Nat.succ_add,Nat.add_right_comm]
    exact (ih p).up (by omega)
  | down _ ih =>
    rw [Nat.succ_add]
    exact (ih p).down

private lemma loop (b : ℕ) :
    ∃ i z, Stable 1 i b z 0 ∧ 2*i ≤ b+1 ∧ 0 < z ∧ z ≤ 3^i := by
  induction b using Nat.twoStepInduction with
  | zero => exact ⟨0,1,.nil _,by decide,by decide,by decide⟩
  | one =>
    have p : Stable (3*1+1) 0 (0+1) 2 0 := (Stable.nil 2).down
    exact ⟨1,2,p.up (by decide),by decide,by decide,by decide⟩
  | more b ih _ =>
    obtain ⟨i,z,p,hi,hz,h⟩ := ih
    have q : Stable (3*1+1) i (b+2) z 0 := p.down.down
    exact ⟨i+1,z,q.up (by omega),by omega,hz,h.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

lemma policy (hf : Feasible d 1 E) :
    ∃ K : ℕ, ∀ᶠ M : ℕ in atTop, ∃ a z e,
      (∀ y, Trace (d+2^M*y) a M (odd a z y) e) ∧ e ≤ E ∧
      2*a ≤ M+K ∧ a ≤ M ∧ 0 < z ∧ z ≤ 3^a := by
  obtain ⟨a,b,e,q,he⟩ := hf
  refine ⟨2*a+1,?_⟩
  filter_upwards [eventually_gt_atTop b,eventually_gt_atTop (2*a)] with M hm hm'
  obtain ⟨i,z,p,hi,hz,h⟩ := loop (M-b)
  have t := stable_append q p (by omega)
  rw [Nat.add_sub_of_le hm.le,Nat.add_zero] at t
  exact ⟨a+i,z,e,t.lift,he,by omega,by omega,hz,h.trans
    (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem half : fraction (2*log 2) = 1/2 := by
  have := log_pos (by norm_num : (1:ℝ)<2)
  rw [fraction]
  field_simp

def cutoff (u : ℝ) := 3/2 + u*(log 2 + log 3/2)

theorem benchmark : rate (2*log 2) = cutoff speed := by
  rw [rate,tailBits,half,cutoff]
  ring

private lemma policy_slack (hc : rate (2*log 2) < C) (K : ℕ) :
    ∃ D ε : ℝ, speed < D ∧ 0 < ε ∧ ∀ᶠ M : ℕ in atTop,
    ∀ a : ℕ, 2*a ≤ M+K →
    (a:ℝ)+M+D*(a*log 3+M*log 2)+ε*M ≤ C*M := by
  rw [benchmark] at hc
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have h₃ := log_pos (by norm_num : (1:ℝ)<3)
  obtain ⟨η,hη,hu⟩ := exists_between
    (div_pos (sub_pos.mpr hc) (show 0 < log 2 + log 3/2 + 1 by positivity))
  let D := speed+η
  have hD : speed < D := lt_add_of_pos_right _ hη
  have hd := speed_pos.trans hD
  have hp : 0 < C-cutoff D-η := by
    rw [lt_div_iff₀ (by positivity)] at hu
    unfold cutoff D at *
    linarith only [hu]
  refine ⟨D,η,hD,hη,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hp).eventually
    (eventually_ge_atTop (((K:ℝ)/2)*(1+D*log 3)))] with M hm a ha
  have h : 2*(a:ℝ) ≤ M+K := by exact_mod_cast ha
  change _ ≤ (C-cutoff D-η)*M at hm
  unfold cutoff at hm
  linarith only [hm,mul_le_mul_of_nonneg_right h (show 0 ≤ 1+D*log 3 by positivity)]

theorem finish (hf : Feasible d 1 E) (hc : rate (2*log 2) < C) :
    ∃ R : ℕ, 20 ≤ R ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop,
      mass (2^M) (fun y => ¬ fast d E C M y) ≤ (2:ℝ)^M*exp (-c*window R M) := by
  obtain ⟨K,hk⟩ := policy hf
  obtain ⟨D,ε,hD,he,h⟩ := policy_slack hc K
  obtain ⟨R,hR,c,hc',hu⟩ := upper 1 hD he
  refine ⟨R,hR,c,hc',?_⟩
  filter_upwards [hk,h,hu] with M hm hh hh'
  obtain ⟨a,z,e,q,he,ha,h₁,hz,h₃⟩ := hm
  apply le_trans _ (hh' a z (by simpa using h₁) hz h₃)
  apply mass_mono le_rfl
  intro y hy hv
  by_contra hn
  apply hv
  refine ⟨a,_,_,q y,he,?_⟩
  unfold Failure at hn
  linarith only [le_of_not_gt hn,hh a ha,
    mul_le_mul_of_nonneg_left (odd_height hz h₃ hy) (speed_pos.trans hD).le]

end Bounds.Prefix
