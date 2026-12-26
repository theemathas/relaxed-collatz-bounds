import Bounds.AggregateLarge
import Bounds.CouplingFamily

/-! The dyadic exception-price frontier has reciprocal decay.
This uses only exact finite dyadic laws and real inequalities. -/

noncomputable section
namespace Bounds.Aggregate
open Density Real Filter

variable {b : ℕ} {t l C B L K : ℝ}

theorem jensen (t s : ℝ) (b : ℕ) :
    exp (s*Price.mean t b) ≤ Price.moment t b s := by
  have h (i : ℕ) : s*Price.A t b i + (1-s*Price.mean t b) ≤ exp (-(s*Price.mean t b))*exp (s*Price.A t b i) := by
    rw [←exp_add]
    linarith only [add_one_le_exp (-(s*Price.mean t b)+s*Price.A t b i)]
  have ht := avg_mono b h
  rw [plus,avg_const,avg_mul,avg_mul] at ht
  change s*Price.mean t b+(1-s*Price.mean t b) ≤ exp (-(s*Price.mean t b))*Price.moment t b s at ht
  rw [exp_neg,←div_eq_inv_mul] at ht
  exact (one_le_div (exp_pos _)).mp (by linarith only [ht])

theorem mean_eventually {p : ℝ} (ht : 0 ≤ t) (h : Price.μ t < p) : ∀ᶠ b : ℕ in atTop, Price.mean t b ≤ p*b := by
  obtain ⟨s,c,ht,hc,hb⟩ := Price.moment_decay t ht h
  filter_upwards [hb] with b h'
  have hs := (jensen t s b).trans h'
  rw [←exp_add,exp_le_exp] at hs
  apply le_of_mul_le_mul_left _ ht
  linarith only [hs,show 0 ≤ c*b by positivity]

theorem compare (ht : 0 ≤ t) (hl : 0 < l) (b : ℕ) :
    exp (l*((b:ℝ)/2-Price.mean t b)) ≤ avg b (payoff t l 0 b) := by
  rw [show l*((b:ℝ)/2-Price.mean t b) = l*(b:ℝ)/2 + (-l)*Price.mean t b by ring,exp_add]
  apply le_trans (mul_le_mul_of_nonneg_left (jensen t (-l) b) (exp_pos _).le)
  rw [Price.moment,←avg_mul]
  apply avg_mono
  intro x
  obtain ⟨a,y,e,p,he⟩ := Price.A_run t ht b x
  have path : Path 0 x b a e := ⟨0,x,a,y,by simp [Start],p,by simp⟩
  rw [←exp_add,payoff,exp_le_exp,he]
  linarith only [mul_le_mul_of_nonneg_left (cost_le ht le_rfl path) hl.le]

theorem uniform_of (hF : Family C) (hC : 1 ≤ C) (hB : C+1000 ≤ B)
    (hK : 100000*B ≤ K) (hL : 400*exp (10*B) ≤ L) (hl : 0 < l) (b : ℕ) :
    Estimate b (3*L/l) l (K*(1+l^2*b)) := by
  have hL' : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hK' : 1000 ≤ K := by linarith only [hK,hB,hC]
  by_cases hb : b < 1000
  · exact tiny (by positivity) hl hK' hb
  by_cases hs : 1 ≤ 100*(l^2*b)
  · have hp : 0 < l^2*b := by linarith
    apply (large hF hC hB hK hL hl hs).weaken
      (le_trans (by positivity) (price_min hL' hl hs)) hl.le (price_max hL' hl hp)
    unfold envelope
    linarith only [hK',log_scale (by norm_num : (0:ℝ)<1) hs,log_one]
  have h : l*√(b:ℝ) ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith
  apply (small hF hC hB hL (by omega : 0 < b) hl).weaken (by positivity) hl.le
  · rw [le_div_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_left h hL'.le,hL']
  linarith only [hK,hB,hC,mul_nonneg (show 0 ≤ K-B by linarith) (show 0 ≤ l^2*b by positivity)]

theorem uniform : ∃ P K : ℝ, 1 ≤ P ∧ 1 ≤ K ∧
    ∀ l : ℝ, 0 < l → ∀ b : ℕ, Estimate b (P/l) l (K*(1+l^2*b)) := by
  obtain ⟨C,hC,hF⟩ := Coupling.family
  let B := C+1000
  let L := 400*exp (10*B)
  have hL : 1 ≤ L := by
    unfold L
    linarith only [add_one_le_exp (10*B),show 1 ≤ B by unfold B; linarith]
  refine ⟨3*L,100000*B,by linarith only [hL],by unfold B; linarith only [hC],?_⟩
  exact fun _ hl b => uniform_of hF hC le_rfl le_rfl le_rfl hl b

theorem rate (ht : 0 ≤ t) (hl : 0 < l) (hK : 1 ≤ K)
    (hu : ∀ b : ℕ, Estimate b t l (K*(1+l^2*b))) :
    1/2 - Price.μ t ≤ 2*K*l := by
  by_contra! h
  obtain ⟨p,hp,hq⟩ := exists_between (show Price.μ t < 1/2-2*K*l by linarith only [h])
  have hs : ∀ᶠ b : ℕ in atTop, 1 ≤ l^2*b :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < l^2)).eventually
      (eventually_ge_atTop 1)
  obtain ⟨b,hb,h₁,h₂⟩ := ((eventually_gt_atTop 0).and
    (hs.and (mean_eventually ht hp))).exists
  have h₃ := exp_le_exp.mp ((compare ht hl b).trans (hu b 0 le_rfl zero_lt_one))
  have h₄ := mul_lt_mul_of_pos_right hq (show 0 < (b:ℝ) by positivity)
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ K by linarith),
    mul_lt_mul_of_pos_left (lt_of_le_of_lt h₂ h₄) hl]

theorem gain : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → 1/2 - Price.μ t ≤ C/t := by
  obtain ⟨P,K,hP,hK,h⟩ := uniform
  have hP' : 0 < P := by linarith
  have hK' : 0 < K := by linarith
  refine ⟨2*K*P,by positivity,?_⟩
  intro t ht
  have ht' : 0 < t := by linarith
  have hu := h (P/t) (by positivity)
  rw [show P/(P/t) = t by field_simp] at hu
  rw [mul_div_assoc]
  exact rate ht'.le (by positivity) hK hu

end Bounds.Aggregate
