import Bounds.LadderPriceInterval
import Bounds.BudgetLimit
import Bounds.LadderSingleSpeed

/-!
# Rational witnesses for the support function of the hard budget

One nonnegative price proves a lower bound. An upper bound uses a
finite grid of prices, monotonicity of the priced speed and a coarse
cutoff for prices beyond the grid.
-/

namespace Bounds.Price.Certificate
open Real Filter Budget
open scoped Topology

variable {ρ a b : ℚ}

structure Support where
  r : ℚ
  test : Lower

def supportTest (ρ a : ℚ) (w : Support) : Bool :=
  decide (0 ≤ w.r) && before w.r (a+w.r*ρ) w.test

theorem support_sound {w : Support} (hρ : 0 ≤ (ρ:ℝ))
    (h : supportTest ρ a w = true) : (a:ℝ) < curve ρ := by
  simp only [supportTest,Bool.and_eq_true,decide_eq_true_eq] at h
  have hr : (0:ℝ) ≤ w.r := by exact_mod_cast h.1
  have ha := before_sound hr h.2
  push_cast at ha
  exact (lt_sub_iff_add_lt.mpr ha).trans_le (price_le hρ hr)

theorem support_complete (hρ : 0 ≤ (ρ:ℝ)) (ha : 0 < (a:ℝ))
    (h : (a:ℝ) < curve ρ) : ∃ w : Support, supportTest ρ a w = true := by
  obtain ⟨⟨r,hr⟩,h'⟩ := exists_lt_of_lt_ciSup h
  change (a:ℝ) < speed r - r*ρ at h'
  let d := speed r - r*ρ - a
  have hd : 0 < d := sub_pos.mpr h'
  have h₁ : 0 < 1+(ρ:ℝ) := by positivity
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn (lt_add_of_pos_right r (div_pos hd h₁))
  have he : ((s:ℝ)-r)*(1+ρ) < d := (lt_div_iff₀ h₁).mp (by linarith only [hs'])
  have hs₀ : 0 ≤ (s:ℝ) := hr.trans hs.le
  have ha' : 0 < (↑(a+s*ρ):ℝ) := by push_cast; positivity
  have he' : (↑(a+s*ρ):ℝ) < speed s := by
    unfold d at he
    push_cast
    linarith only [he,hs,speed_mono hr hs.le]
  obtain ⟨u,hu⟩ := before_complete hs₀ ha' he'
  exact ⟨⟨s,u⟩,by simp [supportTest,hu,show 0 ≤ s by exact_mod_cast hs₀]⟩

structure Mesh where
  M : ℕ
  K : ℕ
  test : Fin K → Upper

def endPrice (M i : ℕ) := (i+1:ℚ)/M
def endValue (ρ b : ℚ) (M i : ℕ) := b+(i:ℚ)/M*ρ

def meshTest (ρ b : ℚ) (w : Mesh) : Bool :=
  decide (0 < b ∧ 0 < w.M ∧ 11*(w.M:ℚ) ≤ w.K*ρ ∧
    ∀ i : Fin w.K, after (endPrice w.M i) (endValue ρ b w.M i) (w.test i) = true)

theorem price_pos (M i : ℕ) : (0:ℝ) ≤ endPrice M i := by
  exact_mod_cast (show (0:ℚ) ≤ endPrice M i by unfold endPrice; positivity)

theorem mesh_sound {w : Mesh} (hρ : 0 ≤ (ρ:ℝ)) (h : meshTest ρ b w = true) :
    curve ρ ≤ (b:ℝ) := by
  unfold meshTest at h
  obtain ⟨hb,hM,hK,ht⟩ := of_decide_eq_true h
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hm : 0 < (w.M:ℝ) := by exact_mod_cast hM
  apply curve_le
  intro r hr
  by_cases hk : r*w.M < (w.K:ℝ)
  · let i : Fin w.K := ⟨⌊r*w.M⌋₊,Nat.floor_lt (by positivity) |>.mpr hk⟩
    have h₀ : (i.val:ℝ)/w.M ≤ r :=
      (div_le_iff₀ hm).mpr (Nat.floor_le (by positivity))
    have h₁ : r ≤ (endPrice w.M i.val:ℝ) := by
      unfold endPrice
      push_cast
      exact (le_div_iff₀ hm).mpr (Nat.lt_floor_add_one _).le
    have h₂ := after_sound (price_pos _ _) (ht i)
    unfold endValue at h₂
    push_cast at h₂
    linarith only [h₂,speed_mono hr h₁,mul_le_mul_of_nonneg_right h₀ hρ]
  have hcap : 11*(w.M:ℝ) ≤ (w.K:ℝ)*ρ := by exact_mod_cast hK
  have hpen : 11 ≤ r*ρ := by
    apply le_of_mul_le_mul_right _ hm
    linarith only [hcap,mul_le_mul_of_nonneg_right (le_of_not_gt hk) hρ]
  have hs := (speed_spec hr).2.1
  rw [response_half] at hs
  have hb₀ : 3/log (4/3) ≤ 10.5 := Single.benchmark_bounds.2.1
  linarith only [hs,hb₀,hpen,hb']

theorem mesh_complete (hρ : 0 < (ρ:ℝ)) (hb : curve ρ < (b:ℝ)) :
    ∃ w : Mesh, meshTest ρ b w = true := by
  have hd : 0 < (b:ℝ)-curve ρ := sub_pos.mpr hb
  have hb₀ := (curve_pos hρ.le).trans hb
  obtain ⟨M,hM⟩ := exists_nat_gt ((ρ:ℝ)/((b:ℝ)-curve ρ))
  have hm : 0 < (M:ℝ) := lt_trans (by positivity) hM
  obtain ⟨K,hK⟩ := exists_nat_gt (11*(M:ℝ)/ρ)
  have hstep : (ρ:ℝ)/M < (b:ℝ)-curve ρ := by
    rw [div_lt_iff₀ hm]
    linarith only [(div_lt_iff₀ hd).mp hM]
  have h (i : Fin K) : speed (endPrice M i) < (endValue ρ b M i:ℝ) := by
    have h₀ := price_le hρ.le (price_pos M i)
    have he : (endPrice M i:ℝ)*ρ = i.val/(M:ℝ)*ρ+(ρ:ℝ)/M := by
      unfold endPrice
      push_cast
      field_simp
    rw [he] at h₀
    unfold endValue
    push_cast
    linarith only [h₀,hstep]
  choose f hf using fun (i : Fin K) => after_complete (price_pos M i) (h i)
  have h₀ : 0 < b := by exact_mod_cast hb₀
  have h₁ : 0 < M := by exact_mod_cast hm
  have h₂ : 11*(M:ℚ) ≤ K*ρ := by exact_mod_cast ((div_lt_iff₀ hρ).mp hK).le
  refine ⟨⟨M,K,f⟩,?_⟩
  rw [meshTest,decide_eq_true_eq]
  exact ⟨h₀,h₁,h₂,hf⟩

end Bounds.Price.Certificate
