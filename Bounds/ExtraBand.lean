import Bounds.ExtraLong
import Bounds.DensityRare

/-! One power gain at the cost of a constant factor in
precision. Small valuations spend few digits per saving. -/
noncomputable section
namespace Bounds.Tao
open Real Filter

variable {E q n d s r i T D : ℕ} {u : ℤ} {F : ℕ → ℤ → ℝ}

def PulseBound (q D : ℕ) : Prop :=
  ∀ d : ℕ, D ≤ d → ∃ T : ℕ, 100*T+1 ≤ d ∧
    ∀ w, Pulses w → mix (2*d) (march w T 0 0) 0 ≤ 1/(q:ℝ)

theorem cash : ∀ᶠ q : ℕ in atTop, rent^q ≤ 1/(q:ℝ) := by
  have ha : 0 < -log rent := neg_pos.mpr (log_neg (by norm_num [rent,atten])
    (by norm_num [rent,atten]))
  filter_upwards [eventually_ge_atTop 1,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Density.poly_exp 1 (by norm_num : (0:ℝ)<1) ha)] with q hq h
  have he : (0:ℝ)<q := by exact_mod_cast hq
  rw [one_mul,pow_one,neg_mul,exp_neg,mul_comm,←log_pow,
    exp_log (by norm_num [rent,atten])] at h
  rw [le_div_iff₀ he,mul_comm]
  rw [←one_div] at h
  exact (le_div_iff₀ (pow_pos (by norm_num [rent,atten]) _)).mp h

theorem band_step (h : Loose E F) (hs : E ≤ s)
    (hq : 0 < q) (hd : q ≤ D) (ht : q*D ≤ s)
    (hh : Band F s (targetMass q n)) (hm : PulseBound q D)
    (hl : ∀ d, D ≤ d → mix (2*d) (levy (n+1) d) 0 ≤ 1)
    (j : ℕ) :
    Band F (40*s+2*D*j) (max (targetMass q (n+1)) (rent^j * targetMass q n)) := by
  induction j with
  | zero =>
    intro r hr k hk
    simp only [pow_zero,one_mul]
    exact (hh r (by omega) k hk).trans (le_max_right ..)
  | succ j ih =>
    intro r hr k hk
    obtain ⟨a,ha,hc⟩ := center k r
    rw [←h.periodic ha]
    rw [Nat.mul_succ] at hr
    have ht' := (Nat.le_mul_of_pos_left D hq).trans ht
    have ha' : ¬3 ∣ a := fun he =>
      hk ((ha.of_dvd (dvd_pow_self _ (by omega : r ≠ 0))).dvd_iff.mp he)
    obtain ⟨d,u,hu,hu₄,hu₃⟩ := remove_four ha'
    rcases le_or_gt D d with he|he
    · subst a
      obtain ⟨T,hT,hp⟩ := hm d he
      exact (long_cost h hs (by omega) hu₃ hu₄ hc hq (hd.trans he) hT hh
        (hp _ (mask_pulses hu₄ _)) (hl _ he)).trans (le_max_left ..)
    have hn : ¬ 4^(d+1) ∣ a := by
      rw [hu,pow_succ]
      exact fun ht => hu₄ ((mul_dvd_mul_iff_left (by positivity)).mp ht)
    apply le_trans (h.short (by omega) ha' hc hn (fun b k _ hb => ih b (by omega) k))
    rw [mul_max_of_nonneg _ _ (by norm_num [rent,atten] : 0 ≤ rent),pow_succ',mul_assoc]
    exact max_le_max (mul_le_of_le_one_left (targetMass_pos hq _).le (by norm_num [rent,atten])) le_rfl

theorem band (h : Loose E F) (hs : E ≤ s)
    (hq : 0 < q) (hd : q ≤ D) (ht : q*D ≤ s)
    (hh : Band F s (targetMass q n)) (hm : PulseBound q D)
    (hl : ∀ d, D ≤ d → mix (2*d) (levy (n+1) d) 0 ≤ 1)
    (he : rent^q ≤ 1/(q:ℝ)) :
    Band F (50*s) (targetMass q (n+1)) := by
  have hb := band_step h hs hq hd ht hh hm hl q
  have ht' : rent^q*targetMass q n ≤ targetMass q (n+1) := by
    unfold targetMass
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (he.trans (by gcongr; norm_num)) (by positivity)
  rw [max_eq_left ht'] at hb
  rw [mul_comm q D] at ht
  intro r hr
  exact hb r (by linarith only [ht,hr])

end Bounds.Tao
