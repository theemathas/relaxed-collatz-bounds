import Bounds.VariableMiddle

/-! A weighted double count over the cut positions. Each first crossing
after the initial horizon contributes at least 1/400. Each position
contributes on average at most 3 exp(-E)/L. -/

noncomputable section
namespace Bounds.Variable
open Density Real Finset
open scoped Classical

def credit (A Q E L : ℝ) (x : ℕ) :=
  ∑ j ∈ indexSet L, if Test A Q E L j x then 1/max (remain L j) 0 else 0

theorem credit_nonneg (A Q E L : ℝ) (x : ℕ) : 0 ≤ credit A Q E L x := by
  refine sum_nonneg (fun _ _ => ?_)
  split <;> positivity

variable {A Q E L P K : ℝ} {x a b y e N : ℕ}

theorem First.credit (p : First A E L x a b y e)
    (hQ : 1 ≤ Q) (hA : 1000000*Q ≤ A) (hE : 1 ≤ E) (hL : 1 ≤ L)
    (hx : 0 < x) (hb : L/4 < b) :
    1/400 ≤ Variable.credit A Q E L x := by
  obtain ⟨S,hS,h⟩ := p.shots hQ hA hE hL hx hb
  have ha : 1000000 ≤ A := by linarith only [hQ,hA]
  have hs := (p.buffer ha hE hL).1
  have hs' : 0 < remain L b := by linarith only [hs]
  have hh : S ⊆ indexSet L := fun j hj => (h j hj).1
  unfold Variable.credit
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => by split <;> positivity))
  apply le_trans (b:=∑ _j ∈ S, 1/(2*remain L b))
  · rw [sum_const,nsmul_eq_mul,hS,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    linarith only [count_low hs]
  apply sum_le_sum
  intro j hj
  obtain ⟨_,h₁,h₂⟩ := h j hj
  have hr : 0 < remain L j := h₂.1
  rw [if_pos h₂,max_eq_left hr.le]
  exact one_div_le_one_div_of_le hr h₁

theorem sum_test (p : Law P K) (hN : 0 < N) (hL : L = log N)
    (hA : 0 ≤ A) (hE : 1 ≤ E) (hLp : 0 < L) (j : ℕ) :
    (∑ x ∈ range N, if Test A (coeff P K) E L j x then 1/max (remain L j) 0 else 0) ≤
      3*N*exp (-E)/L := by
  let s := max (remain L j) 0
  have hs : 0 ≤ s := le_max_right _ _
  have h := mul_le_mul_of_nonneg_right (mass_test p hN hL hA hE j)
    (show 0 ≤ 1/s by positivity)
  rw [mass_eq,sum_mul] at h
  simp only [ite_mul,one_mul,zero_mul] at h
  apply h.trans
  have h₁ : s*(1/s) ≤ 1 := by rw [←mul_div_assoc,mul_one]; exact div_self_le_one s
  change 3*N*(s/L*exp (-E))*(1/s) ≤ _
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 3*N*exp (-E)/L by positivity)
  convert h₂ using 1 <;> ring

theorem mass_credit (p : Law P K) (hN : 0 < N) (hL : L = log N)
    (hA : 0 ≤ A) (hE : 1 ≤ E) (hLp : 1 ≤ L) :
    mass N (fun x => 1/400 ≤ credit A (coeff P K) E L x) ≤
      48000*N*exp (-E) := by
  have hLp' : 0 < L := zero_lt_one.trans_le hLp
  have h₁ : ((indexSet L).card:ℝ) ≤ 40*L := by
    rw [indexSet,card_range]
    linarith only [hLp,Nat.ceil_lt_add_one (show 0 ≤ 20*L by positivity)]
  have h₂ : (∑ x ∈ range N, credit A (coeff P K) E L x) ≤ 120*N*exp (-E) := by
    unfold credit
    rw [sum_comm]
    apply (sum_le_sum fun j _ => sum_test p hN hL hA hE hLp' j).trans
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 3*N*exp (-E)/L)).trans
    exact le_of_eq (by field_simp; ring)
  have h₃ := mass_tilt (N:=N) (credit A (coeff P K) E L) (credit_nonneg _ _ _ _)
    (P:=fun x => 1/400 ≤ credit A (coeff P K) E L x) (w:=1/400) (fun _ _ h => h)
  linarith only [h₂,h₃]

def Small (E L : ℝ) (x : ℕ) := 0 < x ∧ log x+E ≤ L

theorem mass_small_log (hN : 0 < N) (E : ℝ) :
    mass N (Small E (log N)) ≤ 2*N*exp (-E) := by
  have h₁ (x : ℕ) (hx : Small E (log N) x) : (x:ℝ) ≤ N*exp (-E) := by
    rw [←exp_log (Nat.cast_pos.mpr hN),←exp_add]
    exact (log_le_iff_le_exp (Nat.cast_pos.mpr hx.1)).mp (by linarith only [hx.2])
  by_cases h : ∃ x, Small E (log N) x
  · obtain ⟨x,hx⟩ := h
    have hp : (1:ℝ) ≤ x := by exact_mod_cast hx.1
    have h₂ : mass N (Small E (log N)) ≤ N*exp (-E)+1 :=
      mass_width (by positivity) (fun _ _ _ hj =>
        (h₁ _ hj).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    linarith only [h₂,hp,h₁ _ hx]
  rw [mass_zero (fun _ _ h' => h ⟨_,h'⟩)]
  positivity

end Bounds.Variable
