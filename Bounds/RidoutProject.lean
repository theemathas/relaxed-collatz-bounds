import Bounds.RidoutUni
import Bounds.RidoutBoxBasic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Projecting a coefficient tensor one coordinate at a time. The
one-dimensional test needs only the size of the family, even when
the degree is much larger. -/
noncomputable section
namespace Bounds.Ridout
open Polynomial Finset
open scoped Classical

def functional (w : ℕ → ℚ) : ℚ[X] →ₗ[ℚ] ℚ where
  toFun p := p.sum fun d a => a * w d
  map_add' p q := sum_add_index _ _ _ (by simp) (by simp [add_mul])
  map_smul' c p := by
    dsimp
    rw [sum_smul_index _ _ _ (by simp)]
    simp [sum_def,Finset.mul_sum,mul_assoc]

variable {V κ I : Type} [Fintype V] [Fintype κ]

def mix (p : κ → V → ℚ) (c : κ → ℚ) (v : V) : ℚ :=
  ∑ i, c i * p i v

def column (v : V → ℕ) (p : V → ℚ) := ∑ u, monomial (v u) (p u)

private lemma read_sum (p : κ → V → ℚ) (v : V → ℕ) (w : ℕ → ℚ) (c : κ → ℚ) :
    functional w (∑ i, c i • column v (p i)) =
      ∑ u, mix p c u * w (v u) := by
  simp only [column, map_sum, map_smul, smul_eq_mul, mix, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [functional,mul_assoc]

private lemma read_column (p : V → ℚ) (v : V → ℕ) (x : ℚ) (j : ℕ) :
    (column v p).sum (fun d a => a * (d:ℚ)^j * x^d) =
      ∑ u, p u * ((v u:ℚ)^j * x^(v u)) := by
  simp_rw [mul_assoc]
  change functional (fun d => (d:ℚ)^j * x^d) _ = _
  unfold column
  rw [map_sum]
  simp [functional]

theorem project (p : κ → V → ℚ) (v : V → ℕ) (w : ℕ → ℚ) (r : V → ℚ) :
    ∃ S : Finset ℚ, ∀ x ∉ S, ∀ c : κ → ℚ,
      (∑ u, mix p c u * w (v u) * r u) ≠ 0 →
      ∃ j < Fintype.card κ, (∑ u, mix p c u * ((v u:ℚ)^j * x^(v u)) * r u) ≠ 0 := by
  let q := fun i u => p i u * r u
  obtain ⟨S,h⟩ := uni_fintype (fun i => column v (q i))
  refine ⟨S,fun x hx c hc => ?_⟩
  have he (u) : mix q c u = mix p c u * r u := by
    simp [mix,q,Finset.sum_mul,mul_assoc]
  have hn : (∑ i, c i • column v (q i)) ≠ 0 := by
    intro hz
    have ht := read_sum q v w c
    rw [hz,map_zero] at ht
    simp_rw [he] at ht
    apply hc
    exact (sum_congr rfl fun u _ => mul_right_comm ..).trans ht.symm
  obtain ⟨j,hj,ha⟩ := h x hx c hn
  refine ⟨j,hj,?_⟩
  rw [← show (∑ i, c i * (column v (q i)).sum (fun d a => a * (d:ℚ)^j * x^d)) =
      ∑ u, mix p c u * ((v u:ℚ)^j * x^(v u)) * r u from ?_]
  · exact ha
  simp only [mix,q,read_column,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun i _ => by ring

def rows (p : κ → V → ℚ) {D : ℕ} (z : V → Fin (D+1)) (l : κ × Fin (D+1)) (u : V) :=
  if z u = l.2 then p l.1 u else 0

omit [Fintype V] in
theorem mix_rows {D : ℕ} (p : κ → V → ℚ) (c : κ → ℚ) (z : V → Fin (D+1))
    (w : ℕ → ℚ) (u : V) :
    mix (rows p z) (fun l => c l.1 * w l.2.val) u = mix p c u * w (z u).val := by
  rw [mix,Fintype.sum_prod_type,mix,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp [rows,mul_ite,mul_right_comm]
end Bounds.Ridout
