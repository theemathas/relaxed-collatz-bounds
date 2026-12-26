import Bounds.LadderTaoPhase

/-! Orthogonality and inversion on the ternary circle. -/

noncomputable section
namespace Bounds.Tao
open Finset Spread
open scoped Classical

abbrev modn (r : ℕ) := (3:ℕ)^r

def Periodic (r : ℕ) (f : ℤ → ℂ) : Prop :=
  ∀ {a b : ℤ}, a ≡ b [ZMOD 3^r] → f a = f b

variable {r : ℕ} {k : ℤ}

@[simp] theorem χ_zero (r : ℕ) : χ r 0 = 1 := by simp [χ]

theorem χ_iff : χ r k = 1 ↔ (3:ℤ)^r ∣ k := by
  constructor
  · intro h
    let x : ℚ := (k:ℚ)/3^r
    have hh := phase_lower x
    change phase x = 1 at h
    rw [h,sub_self,norm_zero] at hh
    have he : x-(round x:ℚ)=0 := by
      by_contra hn
      exact hh.not_gt (by
        have hp := Rat.cast_pos (K:=ℝ) |>.mpr (abs_pos.mpr hn)
        simpa only [Rat.cast_abs,Rat.cast_sub] using
          mul_pos (by norm_num : (0:ℝ)<4) hp)
    refine ⟨round x,?_⟩
    have hq : (k:ℚ) = 3^r * (round x:ℚ) := by
      rw [mul_comm]
      exact (div_eq_iff (by positivity)).mp (sub_eq_zero.mp he)
    exact_mod_cast hq
  exact fun h => (χ_eq h.modEq_zero_int).trans (χ_zero _)

theorem χ_conj (r : ℕ) (k : ℤ) : (starRingEnd ℂ) (χ r k) = χ r (-k) := by
  rw [χ,χ,phase_conj,Int.cast_neg,neg_div]

theorem χ_power (r : ℕ) (k : ℤ) (i : ℕ) : χ r (i*k) = χ r k^i := by
  rw [χ,χ,Int.cast_mul,Int.cast_natCast,mul_div_assoc,phase_nat_mul]

theorem χ_sum (r : ℕ) (k : ℤ) : ∑ i ∈ range (modn r), χ r (i*k) =
    if (3:ℤ)^r ∣ k then (3:ℂ)^r else 0 := by
  simp_rw [χ_power]
  split
  next h => simp [χ_iff.mpr h,modn]
  next h =>
    have hn := sub_ne_zero.mpr (mt χ_iff.mp h)
    apply mul_right_cancel₀ hn
    rw [zero_mul,geom_sum_mul,←χ_power,sub_eq_zero,χ_iff]
    simp [modn]

def transform (r : ℕ) (f : ℤ → ℂ) (k : ℕ) :=
  ∑ t ∈ range (modn r), f t * χ r ((k:ℤ)* -(t:ℤ))

theorem residue_iff {t : ℕ} (ht : t ∈ range (modn r)) (x : ℤ) :
    (3:ℤ)^r ∣ x-t ↔ x%(3^r) = t := by
  have h : (t:ℤ) < 3^r := by exact_mod_cast mem_range.mp ht
  rw [←Int.modEq_iff_dvd,Int.ModEq,Int.emod_eq_of_lt (Int.natCast_nonneg _) h,eq_comm]

theorem residue_mem (r : ℕ) (x : ℤ) :
    (x%3^r).toNat ∈ range (modn r) := by
  have hx := Int.emod_lt_of_pos x (show 0 < (3:ℤ)^r by positivity)
  have hy := Int.emod_nonneg x (show (3:ℤ)^r ≠ 0 by positivity)
  rw [mem_range,←Int.ofNat_lt,Int.toNat_of_nonneg hy]
  simpa [modn] using hx

theorem inversion {f : ℤ → ℂ} (h : Periodic r f) (x : ℤ) :
    ∑ k ∈ range (modn r), transform r f k * χ r (k*x) = 3^r*f x := by
  unfold transform
  simp_rw [sum_mul,mul_assoc,←χ_add,←mul_add,neg_add_eq_sub]
  rw [sum_comm]
  simp_rw [←mul_sum,χ_sum]
  let t := (x%3^r).toNat
  have ht := residue_mem r x
  have he : (t:ℤ) = x%3^r := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  rw [sum_eq_single_of_mem t ht]
  · rw [if_pos ((residue_iff ht x).mpr he.symm),
       h (show (t:ℤ) ≡ x [ZMOD 3^r] by rw [he]; exact Int.mod_modEq ..),mul_comm]
  intro b hb hn
  rw [if_neg (show ¬(3:ℤ)^r ∣ x-b from fun hd => hn
    (Int.ofNat_inj.mp (((residue_iff hb x).mp hd).symm.trans he.symm))),mul_zero]

end Bounds.Tao
