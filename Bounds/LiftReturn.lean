import Bounds.LiftTriangle

/-! A test at a larger scale can be certified by witnesses at the
smaller scale whose physical time exceeds the short comparison word. -/
noncomputable section
namespace Bounds.Resample
open Real Finset Tao Prefix
open scoped Classical

variable {N d m s t j z : ℕ} {C : ℝ}

theorem move_hit (h : Move C N d s) (ht : (t:ℝ)+m ≤ log (nextN N d s) / 10)
    {x : ℕ} (hv : hit C (nextN N d s) z x) :
    land N (d+m) z C (s+t) (ordinary^[t+m] (2*x+1)) := by
  obtain ⟨l,h₁,h₂,h₃⟩ := hv
  obtain ⟨hl,hu⟩ := h l h₁ h₂
  have he : t+m ≤ l := by exact_mod_cast ht.trans h₁
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he
  refine ⟨k,?_,?_,?_⟩
  · push_cast at hl ⊢; linarith
  · push_cast at hu ⊢; linarith
  rw [add_comm (t+m),Function.iterate_add_apply] at h₃
  exact h₃

theorem fit_next (hj : j < span N (s+t)) :
    2^t * 3^d * (j+2) ≤ nextN N d s := by
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  have h := fit_span hj
  rw [pow_add] at h
  linarith only [Nat.mul_le_mul_left (3^d) h]

def lost (N d m z : ℕ) (C : ℝ) (T : Finset ℕ) (s : ℕ) :=
  ∑ t ∈ T, partMass N d m s (fun b y => ¬land N (d+m) z C b y) t

theorem weight_le (N d s : ℕ) : weight N d s * nextN N d s ≤ 1 := by
  by_cases hn : N = 0
  · simp [weight,hn]
  rw [weight,div_mul_eq_mul_div,div_le_one (by positivity)]
  unfold nextN
  exact_mod_cast Nat.mul_div_le (3^d*N) (2^s)

theorem lost_le (hm : 0 < m) (h : Move C N d s) {T : Finset ℕ}
    (ht : ∀ t ∈ T, (t:ℝ)+m ≤ log (nextN N d s) / 10) :
    lost N d m z C T s ≤ fail C z (nextN N d s) := by
  have h₀ := count (N:=nextN N d s) (r:=m) (c:=d) (J:=fun t => span N (s+t)) (S:=T)
    (P:=fun t y => ¬land N (d+m) z C (s+t) y) (Q:=fun x => ¬hit C (nextN N d s) z x) hm
    (fun _ _ _ hj => fit_next hj)
    (fun t h' _ hp hv => hp (move_hit h (ht t h') hv))
  simp only [lost,partMass,←mul_sum]
  have hp : 0 ≤ weight N d s := by unfold weight; positivity
  apply le_trans (mul_le_mul_of_nonneg_left h₀ hp)
  let M := nextN N d s
  let P := fun x => ¬hit C M z x
  change weight N d s * Density.mass M P ≤ Density.mass M P / M
  by_cases hM : M = 0
  · simp [hM,Density.mass]
  rw [le_div_iff₀ (by positivity),mul_right_comm]
  exact mul_le_of_le_one_left (Density.mass_nonneg ..) (weight_le ..)

theorem stack_total (J : ℕ → ℕ) (P : ℕ → ℕ → Prop) (r c b : ℕ) :
    stack J r c P b + stack J r c (fun b y => ¬P b y) b =
    ((words b r).card:ℝ)*3^c*J b := by
  unfold stack
  rw [←sum_add_distrib]
  trans ∑ _ ∈ words b r, ∑ _ ∈ range (3^c), ∑ _ ∈ range (J b), (1:ℝ)
  · refine sum_congr rfl fun w _ => ?_
    rw [←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [←sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : P b (place r c b w i j) <;> simp [units,h]
  simp [mul_assoc]

theorem total (hN : 0 < N) (s t d m z : ℕ) (C : ℝ) :
    partMass N d m s (land N (d+m) z C) t +
    partMass N d m s (fun b y => ¬land N (d+m) z C b y) t =
    prob m t * ((2:ℝ)^(s+t) * span N (s+t) / N) := by
  unfold partMass prob weight
  rw [←mul_add,stack_total _ (fun t => land N (d+m) z C (s+t)),pow_add]
  field_simp

end Bounds.Resample
