import Bounds.Block
import Bounds.LadderScale
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Find

/-!
# A quantified multiplicative step

Use the external project's normalized orbit and its noncoincidence
lemma, keeping the bound on the two pigeonhole indices. Either the
ratio or its reciprocal is slightly above 1. Its denominator controls
how small the error can be.
-/

namespace Bounds.Ladder
open RelaxedCollatz Finset

private theorem close_orbits (N : ℕ) :
    ∃ i j, i < j ∧ j ≤ N+1 ∧
      (N:ℚ) * (orbit j - orbit i) ≤ 1 ∧
      (N:ℚ) * (orbit i - orbit j) ≤ 1 := by
  let f (i : ℕ) := (N:ℚ) * (orbit i - 1)
  have hf (i : ℕ) : 0 ≤ f i ∧ f i ≤ N := by
    unfold f
    constructor
    · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (orbit_mem i).1.le)
    · exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [(orbit_mem i).2])
  let q (i : Fin (N+2)) : Fin (N+1) :=
    ⟨⌊f i⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (hf i).2)⟩
  obtain ⟨u,v,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt q (by simp)
  have eq : ⌊f u⌋₊ = ⌊f v⌋₊ := congrArg Fin.val he
  have huv : f u - f v ≤ 1 := by
    have := Nat.lt_floor_add_one (f u)
    rw [eq] at this
    linarith [Nat.floor_le (hf v).1]
  have hvu : f v - f u ≤ 1 := by
    have := Nat.lt_floor_add_one (f v)
    rw [← eq] at this
    linarith [Nat.floor_le (hf u).1]
  unfold f at huv hvu
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨u,v,h,by omega,by linarith,by linarith⟩
  · exact ⟨v,u,h,by omega,by linarith,by linarith⟩

private theorem height_le (j : ℕ) : height j ≤ 2*j+1 := by
  apply Nat.succ_le_succ
  have h : (3:ℕ)^j ≤ 2^(2*j) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact (Nat.log_mono_right h).trans (Nat.log_pow (by decide) _).le

private theorem step_ratio (N : ℕ) :
    ∃ t v, t ≤ N+1 ∧ v ≤ 2*N+3 ∧ ratio t v ≠ 1 ∧
      (N:ℚ) * (ratio t v - 1) ≤ 1 ∧
      (N:ℚ) * ((ratio t v)⁻¹ - 1) ≤ 1 := by
  obtain ⟨i,j,hij,hj,h₁,h₂⟩ := close_orbits N
  have hh : height i ≤ height j := by
    unfold height
    exact Nat.add_le_add_right (Nat.log_mono_right
      (Nat.pow_le_pow_right (by decide) hij.le)) _
  let R := ratio (j-i) (height j-height i)
  have hor : orbit j = orbit i * R := by
    unfold R orbit
    rw [← ratio_mul, Nat.add_sub_of_le hij.le, Nat.add_sub_of_le hh]
  have hi : 1 < orbit i := (orbit_mem i).1
  have hjp : 1 < orbit j := (orbit_mem j).1
  refine ⟨j-i,height j-height i,by omega,by have := height_le j; omega,
    ratio_ne_one (by omega), ?_, ?_⟩
  · change (N:ℚ) * (R-1) ≤ 1
    apply le_of_mul_le_mul_right _ (show 0 < orbit i by linarith)
    rw [hor] at h₁
    linarith
  · change (N:ℚ) * (R⁻¹-1) ≤ 1
    have hR : R ≠ 0 := (RelaxedCollatz.ratio_pos _ _).ne'
    have hx : orbit i = orbit j * R⁻¹ := by rw [hor,mul_inv_cancel_right₀ hR]
    apply le_of_mul_le_mul_right _ (show 0 < orbit j by linarith)
    rw [hx] at h₂
    linarith

private theorem ratio_gap {p q u : ℕ} {r : ℚ} (hq : 0 < q) (hu : q ≤ 2^u)
    (hr : (p:ℚ) / q = r) (hr' : 1 < r) :
    1 ≤ 2^u * (r-1) := by
  have hq' : 0 < (q:ℚ) := by exact_mod_cast hq
  have h : q < p := by
    rw [← hr,lt_div_iff₀ hq',one_mul] at hr'
    exact_mod_cast hr'
  have he : (p:ℚ) = r*q := (div_eq_iff hq'.ne').mp hr
  have : (q:ℚ)+1 ≤ p := by exact_mod_cast h
  calc
    _ ≤ (q:ℚ)*(r-1) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (by linarith)

private theorem gap_exponent {d u : ℕ} {r : ℚ}
    (hr : 1 < r) (hd : 2^d*(r-1) ≤ 1) (hu : 1 ≤ 2^u*(r-1)) (hdu : d ≤ u) :
    ∃ h : ℕ, d ≤ h ∧ h ≤ u ∧ 2^h*(r-1) ≤ 1 ∧ 1 ≤ 2^(h+2)*((r-1)/r) := by
  classical
  let P (j : ℕ) := 2^j*(r-1) ≤ 1
  let h := Nat.findGreatest P u
  have hd' : P d := hd
  have hmax : h ≤ u := Nat.findGreatest_le _
  refine ⟨h,Nat.le_findGreatest hdu hd',hmax,Nat.findGreatest_spec hdu hd',?_⟩
  apply gamma_lower hr
  · by_cases h₁ : h < u
    · have hn : ¬P (h+1) := Nat.findGreatest_is_greatest (by omega : h < h+1) h₁
      exact le_of_not_ge hn
    · have : h = u := by omega
      rw [this,pow_succ]
      linarith
  · have h₂ : (1:ℚ) ≤ 2^d := one_le_pow₀ (by norm_num)
    linarith [mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hr.le)]

private theorem sample_budget {s d N m : ℕ} (hs : 3 ≤ s) (hd : s ≤ d)
    (hN : N = 2^d) (hm : 2^(4*d) ≤ m) :
    (2*N+3)*s ≤ m := by
  have hsN : s ≤ N := by
    rw [hN]
    exact hd.trans d.lt_two_pow_self.le
  have h3N : 3*N ≤ N*N := Nat.mul_le_mul_right _ (le_trans hs hsN)
  have h4N : N*N*N ≤ N^4 := by
    rw [show N*N*N = N^3 by ring]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ ≤ N*N*N := Nat.mul_le_mul (by omega) hsN
    _ ≤ N^4 := h4N
    _ = 2^(4*d) := by rw [hN,mul_comm 4 _,pow_mul]
    _ ≤ m := hm

/-- The orientations are kept explicit so a sample can be reversed
without taking negative powers. -/
theorem grid_step_of_degree {s d m : ℕ} (hs : 3 ≤ s) (hd : s ≤ d) (hm : 2^(4*d) ≤ m) :
    ∃ (t v h : ℕ) (r : ℚ),
      v*s ≤ m ∧ h*s ≤ m ∧ d ≤ h ∧
      1 < r ∧ r ≤ 2 ∧ 2^h*(r-1) ≤ 1 ∧ 1 ≤ 2^(h+2)*((r-1)/r) ∧
      (ratio t v = r ∨ ratio t v * r = 1) := by
  let N := 2^d
  have hbudget := sample_budget (N := N) hs hd rfl hm
  obtain ⟨t,v,ht,hv,hne,h₁,h₂⟩ := step_ratio N
  have hv' : v*s ≤ m := (Nat.mul_le_mul_right s hv).trans hbudget
  have hspec : ∃ r : ℚ, 1 < r ∧ (N:ℚ)*(r-1) ≤ 1 ∧
      1 ≤ 2^(2*N+3) * (r-1) ∧ (ratio t v = r ∨ ratio t v * r = 1) := by
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have hp : 0 < ratio t v := RelaxedCollatz.ratio_pos _ _
      have hr : 1 < (ratio t v)⁻¹ := (one_lt_inv₀ hp).mpr hlt
      refine ⟨_,hr,h₂,?_,.inr (mul_inv_cancel₀ hp.ne')⟩
      apply ratio_gap (p := 3^t) (q := 2^v) (by positivity)
        (Nat.pow_le_pow_right (by decide) hv) _ hr
      simp [ratio]
    · refine ⟨_,hgt,h₁,?_,.inl rfl⟩
      have hu : (3:ℕ)^t ≤ 2^(2*N+3) := by
        calc
          _ ≤ (2^2)^t := Nat.pow_le_pow_left (by decide) _
          _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
      exact ratio_gap (p:=2^v) (by positivity) hu (by simp [ratio]) hgt
  obtain ⟨r,hr,ha,hb,hw⟩ := hspec
  have hN : d ≤ 2*N+3 := by
    have : d ≤ N := d.lt_two_pow_self.le
    omega
  have ha' : 2^d*(r-1) ≤ 1 := by simpa [N] using ha
  obtain ⟨h,h₁,h₂,h₃,h₄⟩ := gap_exponent hr ha' hb hN
  have hn : (1:ℚ) ≤ N := by exact_mod_cast (show 1 ≤ N by exact Nat.one_le_pow _ _ (by decide))
  have hr' : r ≤ 2 := by linarith [mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hr.le)]
  exact ⟨t,v,h,r,hv',(Nat.mul_le_mul_right _ h₂).trans hbudget,h₁,hr,hr',h₃,h₄,hw⟩

theorem grid_step {s m : ℕ} (hs : 3 ≤ s) (hm : 2^(4*s^2) ≤ m) :
    ∃ (t v h : ℕ) (r : ℚ),
      v*s ≤ m ∧ h*s ≤ m ∧ s^2 ≤ h ∧
      1 < r ∧ r ≤ 2 ∧ 2^h*(r-1) ≤ 1 ∧ 1 ≤ 2^(h+2)*((r-1)/r) ∧
      (ratio t v = r ∨ ratio t v * r = 1) := by
  exact grid_step_of_degree hs (Nat.le_self_pow (by decide : 2 ≠ 0) s) hm

end Bounds.Ladder
