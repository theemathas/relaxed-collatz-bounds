import Bounds.LadderTaoFrame

/-! The initial centered representative controls the number of
unattenuated pairs and the remaining relative frequency. -/

noncomputable section
namespace Bounds.Tao
open scoped Classical

variable {k u : ℤ} {r d i T : ℕ}

theorem center (k : ℤ) (r : ℕ) :
    ∃ a : ℤ, a ≡ k [ZMOD 3^r] ∧ 2*|a| ≤ 3^r := by
  have h₁ := Int.emod_nonneg k (show (3:ℤ)^r ≠ 0 by positivity)
  have h₂ := Int.emod_lt_of_pos k (show (0:ℤ) < 3^r by positivity)
  by_cases h : 2*(k%3^r) ≤ 3^r
  · exact ⟨_,Int.mod_modEq k _,by rwa [abs_of_nonneg h₁]⟩
  exact ⟨k%3^r-3^r,(Int.sub_modulus_modEq_iff ..).mpr (Int.mod_modEq k _),by
    rw [abs_of_neg (sub_neg.mpr h₂)]
    omega⟩

theorem remove_four (hk : ¬ 3 ∣ k) : ∃ d : ℕ, ∃ u : ℤ,
    k=4^d*u ∧ ¬ 4 ∣ u ∧ ¬ 3 ∣ u := by
  have hp : k ≠ 0 := by rintro rfl; simp at hk
  have hx : ∃ t : ℕ, ¬ (4:ℤ)^t ∣ k := by
    obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt k.natAbs (show 1 < (4:ℕ) by decide)
    exact ⟨t,fun hd => hp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      (by rw [Int.natAbs_pow]; exact ht))⟩
  have hd := Nat.find_spec hx
  have ht : Nat.find hx ≠ 0 := by
    intro h
    rw [h,pow_zero] at hd
    exact hd (one_dvd _)
  let d := Nat.find hx - 1
  have hu := not_not.mp (Nat.find_min hx (show d < Nat.find hx by unfold d; omega))
  obtain ⟨u,hu⟩ := hu
  refine ⟨d,u,hu,?_,fun h => hk (hu ▸ dvd_mul_of_dvd_right h _)⟩
  intro h
  apply hd
  rw [show Nat.find hx=d+1 by unfold d; omega,pow_succ]
  exact dvd_trans (mul_dvd_mul_left _ h) (dvd_of_eq hu.symm)

theorem remove_precision (hk : 2*|4^d*u| ≤ 3^r) (hu : ¬ 3 ∣ u) :
    5*d ≤ 4*r := by
  have hp : (1:ℤ) ≤ |u| := by
    have h : u ≠ 0 := by rintro rfl; simp at hu
    exact Int.add_one_le_of_lt (abs_pos.mpr h)
  rw [abs_mul,abs_of_pos (show (0:ℤ) < 4^d by positivity)] at hk
  have h : (4:ℤ)^d ≤ 3^r := by
    linarith only [hk,mul_le_mul_of_nonneg_left hp (show (0:ℤ) ≤ 4^d by positivity),
      show (0:ℤ) < 4^d by positivity]
  apply (pow_le_pow_iff_right₀ (show (1:ℤ)<3 by decide)).mp
  rw [pow_mul,mul_comm 4 r,pow_mul]
  exact (pow_le_pow_left₀ (by decide) (by decide : (3:ℤ)^5 ≤ 4^4) d).trans
    (by rw [←pow_mul,mul_comm,pow_mul]; exact pow_le_pow_left₀ (by positivity) h _)

theorem remaining (hk : 2*|4^d*u| ≤ 3^r) (h₁ : 5*d ≤ 4*r)
    (h₂ : 100*T+1 ≤ d) (h₃ : 6*i ≤ 7*d) :
    |u| ≤ 3^(r-i-2*T) := by
  have he : (3:ℤ)^(i+2*T) ≤ 4^d := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 12 ≠ 0)).mp
    rw [←pow_mul,←pow_mul,mul_comm d,pow_mul (4:ℤ)]
    apply le_trans _ (pow_le_pow_left₀ (by decide) (by decide : (3:ℤ)^15 ≤ 4^12) d)
    rw [←pow_mul]
    exact pow_le_pow_right₀ (by decide) (by omega)
  rw [abs_mul,abs_of_pos (show (0:ℤ) < 4^d by positivity)] at hk
  apply le_of_mul_le_mul_left _ (show 0 < (3:ℤ)^(i+2*T) by positivity)
  rw [←pow_add,show i+2*T+(r-i-2*T)=r by omega]
  linarith only [hk,mul_le_mul_of_nonneg_right he (abs_nonneg u),
    mul_nonneg (show 0 ≤ (4:ℤ)^d by positivity) (abs_nonneg u)]

end Bounds.Tao
