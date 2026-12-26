import Bounds.SpeedTilt
import Bounds.DensityNumerical
import Bounds.DensityUpper

/-! The exact limiting shortest-path speed, with two quantitative tails. -/

noncomputable section
namespace Bounds.Speed
open Density Real Finset Filter
open scoped Classical

theorem under_mod (p : ℝ) (b x : ℕ) : Under p b (x%2^b) ↔ Under p b x := by
  unfold Under
  rw [best_mod]

theorem under_decay {p : ℝ} (hp : 0 < p) (hp' : p < μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b : ℕ in atTop, ∀ M : ℕ,
      mass M (Fits b (p*b) (p*b)) ≤ ((M:ℝ)+2^b)*exp (-c*b) := by
  obtain ⟨c,hc,h⟩ := under_bound hp hp'
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with b hb M
  obtain ⟨D,hD,hd⟩ := (hb.and (eventually_ge_atTop b)).exists
  have hf : ∀ x, ind (Under p b) (x%2^b) = ind (Under p b) x := by
    intro x
    simp [ind,under_mod]
  have hmean : avg b (ind (Under p b)) ≤ exp (-c*b) := by
    rw [mass_two] at hD
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [avg_large z _ hf] at hD
    exact le_of_mul_le_mul_left hD (by positivity)
  have hu (A : ℕ) : mass (2^b) (fun j => Under p b (A+j)) ≤
      ((2^b:ℕ):ℝ)*exp (-c*b) := by
    rw [mass_two,Nat.cast_pow,Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [one_mul] using
      ((avg_odd (ind (Under p b)) hf A 1 (by decide)).le.trans hmean)
  have hh := mass_complete (N:=M) (by positivity : 0 < 2^b) (exp_pos (-c*b)).le hu
  rw [Nat.cast_pow,Nat.cast_ofNat] at hh
  apply le_trans _ hh
  apply mass_mono le_rfl
  rintro x _ ⟨a,y,e,t,ha,_⟩
  exact (Nat.cast_le.mpr (best_le t.runs)).trans ha

end Bounds.Speed

namespace Bounds.Density
open Real Finset Filter
open scoped Classical

/-- The missing half of the speed bound. A faster fixed coefficient occurs
on at most N exp(-c log N) integers below N for all large N. -/
theorem lower_of_speed {C : ℝ} (hC : C < speed) :
    Rare 1 (fun x => tau x < C*log x) := by
  by_cases hl : C ≤ 3.49
  · exact elementary_lower.mono fun x h =>
      h.trans_le (mul_le_mul_of_nonneg_right hl (log_nat_nonneg x))
  have hc : 0 < C := by linarith
  have h₀ := (lt_div_iff₀ (drift_half μ_half)).mp hC
  have hp : 0 < μ := by
    by_contra! he
    have hz := le_antisymm he μ_nonneg
    rw [hz,drift,zero_mul,sub_zero] at h₀
    nlinarith only [h₀,log_two_gt_d9,hc,hl]
  have hg : 0 < 1+μ-C*drift μ := by linarith
  have h3 := log_pos (by norm_num : (1:ℝ) < 3)
  have hd : 0 < 1+C*log 3 := by positivity
  obtain ⟨d,hd₀,h⟩ := exists_between
    (lt_min hp (div_pos hg hd))
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp h
  have hprice : C*drift (μ-d) < 1+(μ-d) := by
    have h' := (lt_div_iff₀ hd).mp hd₂
    unfold drift at *
    linarith only [h']
  have hpos : 0 < μ-d := by linarith
  have hμ : μ-d < μ := by linarith
  have hdr := drift_half (hμ.le.trans μ_half)
  obtain ⟨_,h₁,h₂⟩ := Speed.under_decay hpos hμ
  obtain ⟨_,_,hr⟩ := lower_transfer hc hpos.le hdr hprice zero_lt_one
    (unlikely_of_exact h₁ hdr h₂)
  exact lower_tau_of_fast hr

theorem speed_tails {ε : ℝ} (he : 0 < ε) :
    Rare 1 (fun x => tau x < (speed-ε)*log x) ∧
    Rare 2 (fun x => (speed+ε)*log x < tau x) :=
  ⟨lower_of_speed (by linarith), upper_speed he⟩

theorem Rare.relax {k : ℕ} {P : ℕ → Prop} (h : Rare 1 P) (hk : 0 < k) :
    Rare k P := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [h,(rad_tendsto hk).eventually (eventually_ge_atTop (1:ℝ))] with N hn hh
  apply hn.trans
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonpos_left _ (by linarith)
  rw [rad_one,← rad_pow hk]
  simpa only [pow_one] using pow_le_pow_right₀ hh hk

/-- Shortest relaxed length divided by the natural logarithm converges
to the explicit variational constant in natural density. -/
theorem typical_speed {ε : ℝ} (he : 0 < ε) :
    ZeroDensity (fun x => ε ≤ |(tau x:ℝ)/log x - speed|) := by
  obtain ⟨hl,hu⟩ := speed_tails (half_pos he)
  apply Rare.zero _ (by decide : 0 < 2)
  apply ((hl.relax (by decide : 0 < 2)).or hu (by decide)).mono_eventually (by decide)
  filter_upwards [eventually_ge_atTop 2] with x hx hh
  have hx' : 0 < log x := log_pos (by exact_mod_cast show 1 < x by omega)
  by_contra! h
  have h₁ := (le_div_iff₀ hx').mpr h.1
  have h₂ := (div_le_iff₀ hx').mpr h.2
  exact hh.not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)

end Bounds.Density
