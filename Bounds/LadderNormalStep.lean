import Bounds.LadderNormal

/-!
# Transport of the characteristic function on odd inputs
-/

noncomputable section
namespace Bounds.Normal
open Real Finset Variable Plan Filter Clock Resample
open scoped Classical

variable {N R d H l : ℕ} {t : ℝ}

theorem atom (P : ℕ → Prop) (k : ℕ) :
    (Density.mass N P:ℂ)*phase t k =
      ∑ x ∈ range N, if P x then phase t k else 0 := by
  rw [Density.mass_eq,Complex.ofReal_sum,sum_mul]
  exact sum_congr rfl fun x _ => by by_cases h : P x <;> simp [h]

theorem integrate (h : ∀ x<N, l+score R (2*x+1) ≤ H) :
    ∑ k ∈ range (H+1), (freq N R l (fun z => z=k):ℂ)*phase t k =
      phase t l * odd N R t := by
  have he (k : ℕ) :
      (freq N R l (fun z => z=k):ℂ)*phase t k =
      (∑ x ∈ range N, if l+score R (2*x+1)=k then phase t k else 0)*(N:ℂ)⁻¹ := by
    unfold freq
    rw [Complex.ofReal_div,Complex.ofReal_natCast,div_mul_eq_mul_div,atom,div_eq_mul_inv]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    by_cases ht : l+score R (2*x+1)=k <;> simp [ht]
  simp_rw [he]
  rw [←sum_mul,sum_comm,odd,mean,div_eq_mul_inv,←mul_assoc,mul_sum]
  refine congrArg (· * (N:ℂ)⁻¹) (sum_congr rfl fun x hx => ?_)
  have hk := h x (mem_range.mp hx)
  rw [sum_ite_eq,if_pos (mem_range.mpr (Nat.lt_succ_of_le hk)),Nat.cast_add,phase_add]

def transform (N R d : ℕ) (t : ℝ) :=
  ∑ s ∈ times d, (prob d s:ℂ)*(phase t (s+d)*odd (nextN N d s) R t)

theorem observed (sz : Size N d) :
    ∑ k ∈ range (cap R d+1), (blend N R d (fun z => z=k):ℂ)*phase t k =
      transform N R d t := by
  simp only [blend,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  have hb : Band d (nextN N d s) := .next (Clock.step sz (le_refl ε) hs rfl)
  have hh : ∀ x<nextN N d s, (s+d)+score R (2*x+1) ≤ cap R d := by
    intro x hx
    have hv := hb.score sz.hd hx R
    have := early hs
    unfold cap
    omega
  simp only [mul_assoc]
  rw [←mul_sum,integrate hh,Nat.cast_add]

theorem bound (sz : Size N d) (h : Setup R d) (t : ℝ) :
    ‖odd N R t - transform N R d t‖ ≤ ((cap R d:ℝ)+1)*(1/(d:ℝ)^7) := by
  have ht : ∀ x<N, 0+score R (2*x+1) ≤ cap R d := by
    intro x hx
    have hv := (Band.self sz).score sz.hd hx R
    unfold cap
    omega
  have he := integrate (t:=t) ht
  rw [Nat.cast_zero,show phase t 0 = 1 by simp [phase],one_mul] at he
  rw [←he,←observed sz,←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply le_trans (b:=∑ _ ∈ range (cap R d+1), (1:ℝ)/d^7)
  · apply sum_le_sum
    intro j _
    rw [←sub_mul,norm_mul,modulus,mul_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact h.2.2 N sz _
  simp [nsmul_eq_mul]

theorem step (R : ℕ) (hr : 1≤R) :
    ∀ᶠ d : ℕ in atTop, ∀ N, Size N d → ∀ t : ℝ,
      ‖odd N R t - transform N R d t‖ ≤ 1/(d:ℝ)^3 := by
  filter_upwards [setup hr,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (R*5000^2+5:ℝ))] with d h hd he N sz t
  apply (bound sz h t).trans
  have hp : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd' := zero_lt_one.trans_le hp
  unfold cap
  push_cast
  field_simp
  have h₁ : (d:ℝ) ≤ d^2 := by linarith only [mul_le_mul_of_nonneg_right hp hd'.le]
  linarith only [mul_le_mul_of_nonneg_left (he.trans h₁) (sq_nonneg (d:ℝ)),h₁,hp]

end Bounds.Normal
