import Bounds.HorizonStep

/-! Uniform control of the least up count at every halving
horizon, also in comparison with any earlier prefix. -/
noncomputable section
namespace Bounds.Horizon
open RelaxedCollatz Density Real

theorem rat (H x : ℕ) {ρ : ℚ} (hp : 0 < ρ) (h : Enough ρ) :
    ρ ≤ ratio (best H x) H := by
  induction H using Nat.strong_induction_on generalizing x with
  | h H ih =>
    let X := x + 2^H*50000
    have hx : 50000 ≤ X := le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0<2^H))
      (Nat.le_add_left ..)
    rw [←best_shift x H 50000]
    change ρ ≤ ratio (best H X) H
    suffices he : ∃ a y, Runs X a H y ∧ ρ ≤ ratio a H by
      obtain ⟨a,y,p,ha⟩ := he
      apply ha.trans
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3) (best_le p))
    rcases stop h hx H with he|⟨a,b,y,p,hb,hr⟩
    · exact he
    have hb' : 0 < b := by
      by_contra! he
      rw [ratio,Nat.eq_zero_of_le_zero he,pow_zero] at hr
      exact (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)).not_gt hr
    have hh := ih (H-b) (by omega) y
    obtain ⟨z,q⟩ := best_run (H-b) y
    have pq := p.append q
    rw [Nat.add_sub_of_le hb] at pq
    refine ⟨_,_,pq,?_⟩
    have hu := mul_le_mul hr.le hh hp.le (ratio_pos ..).le
    rw [one_mul,←ratio_append,Nat.add_sub_of_le hb] at hu
    exact hu

def Guard (S : ℝ) : Prop :=
  ∀ {x H a b y : ℕ}, Runs x a b y → b ≤ H →
    slope (best H x) H ≤ S * slope a b

theorem bound : ∃ S : ℝ, 1 ≤ S ∧ Guard S := by
  obtain ⟨ρ,hp,h⟩ := small
  have hρ : 0 < (ρ:ℝ) := by exact_mod_cast hp
  have unif (H x : ℕ) : slope (best H x) H ≤ 1/(ρ:ℝ) := by
    have r := rat H x hp h
    unfold ratio at r
    have t : (ρ:ℝ) ≤ 2^H / 3^(best H x) := by
      have t := Rat.cast_le (K:=ℝ) |>.mpr r
      push_cast at t
      exact t
    unfold slope
    rw [le_div_iff₀ (by positivity)] at t
    rw [div_le_div_iff₀ (by positivity) hρ,mul_comm,one_mul]
    exact t
  refine ⟨1/(ρ:ℝ),by simpa using unif 0 0,?_⟩
  intro x H a b y p hb
  obtain ⟨z,q⟩ := best_run (H-b) y
  have pq := p.append q
  rw [Nat.add_sub_of_le hb] at pq
  apply le_trans (b:=slope (a+best (H-b) y) H)
  · exact div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (best_le pq)) (by positivity)
  have hu := mul_le_mul_of_nonneg_left (unif (H-b) y) (slope_pos a b).le
  rw [←slope_add,Nat.add_sub_of_le hb,mul_comm] at hu
  exact hu

end Bounds.Horizon
