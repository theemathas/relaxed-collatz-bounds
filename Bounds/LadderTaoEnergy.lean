import Bounds.LadderTaoOrtho

/-!
# Energy estimates for the finite character transform
-/

noncomputable section
namespace Bounds.Tao
open Finset
open scoped Classical

variable {r : ℕ} {M : ℝ} {α : Type}

def wave (s : Finset α) (u : α → ℤ) (a : α → ℂ) (r k : ℕ) : ℂ :=
  ∑ x ∈ s, a x * χ r (k*u x)

private theorem wave_square (s : Finset α) (u : α → ℤ) (a : α → ℂ) (r k : ℕ) :
    ((‖wave s u a r k‖^2:ℝ):ℂ) =
    ∑ x ∈ s, ∑ y ∈ s, a x * (starRingEnd ℂ) (a y) * χ r (k*(u x-u y)) := by
  rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  unfold wave
  rw [map_sum,mul_comm,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [map_mul,χ_conj,sub_eq_add_neg,mul_add,mul_neg,χ_add]
  ring

theorem energy (s : Finset α) (u : α → ℤ) (a : α → ℂ)
    (ha : ∀ x ∈ s, ‖a x‖ ≤ 1)
    (hm : ∀ x ∈ s, ((s.filter (fun y => (3:ℤ)^r ∣ u x - u y)).card:ℝ) ≤ M) :
    ∑ k ∈ range (modn r), ‖wave s u a r k‖^2 ≤ s.card*(M*3^r) := by
  have hp : 0 ≤ ∑ k ∈ range (modn r), ‖wave s u a r k‖^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [←Real.norm_of_nonneg hp,←Complex.norm_real,Complex.ofReal_sum]
  simp_rw [wave_square]
  rw [sum_comm]
  apply (norm_sum_le ..).trans
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro x hx
  rw [sum_comm]
  simp_rw [←mul_sum,χ_sum,mul_ite,mul_zero,←sum_filter]
  apply (norm_sum_le ..).trans
  set v := s.filter (fun y => (3:ℤ)^r ∣ u x-u y)
  apply le_trans _ (mul_le_mul_of_nonneg_right (hm x hx) (by positivity : (0:ℝ) ≤ 3^r))
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro y hy
  rw [norm_mul,norm_mul,Complex.norm_conj,norm_pow,Complex.norm_ofNat]
  exact mul_le_of_le_one_left (by positivity)
    (mul_le_one₀ (ha x hx) (norm_nonneg _) (ha y (mem_filter.mp hy).1))

theorem transform_energy {f : ℤ → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (r : ℕ) :
    ∑ k ∈ range (modn r), ‖transform r f k‖^2 ≤ ((3:ℝ)^r)^2 := by
  let u (x : ℕ) := -(x:ℤ)
  have h (x) (hx : x ∈ range (modn r)) :
      (((range (modn r)).filter (fun y => (3:ℤ)^r ∣ u x-u y)).card:ℝ) ≤ 1 := by
    have hh : (range (modn r)).filter (fun y => (3:ℤ)^r ∣ u x-u y) ⊆ {x} := by
      intro y hy
      obtain ⟨hy,hxy⟩ := mem_filter.mp hy
      have he : (3:ℤ)^r ∣ (y:ℤ)-x := by simpa [u,neg_add_eq_sub] using hxy
      have hy' : (y:ℤ) < 3^r := by exact_mod_cast mem_range.mp hy
      exact mem_singleton.mpr (Int.ofNat_inj.mp (by
        simpa only [Int.emod_eq_of_lt (Int.natCast_nonneg _) hy'] using
          (residue_iff hx y).mp he))
    exact_mod_cast (card_le_card hh).trans (card_singleton _).le
  simpa [modn,sq,transform,wave,u] using energy _ u (fun x => f x) (fun _ _ => hf _) h

end Bounds.Tao
