import Bounds.LadderCapUpper
import Bounds.VariableLower
import Bounds.ProgressOrdinary

/-!
# Simultaneous variable-budget bounds

Use a grid evenly spaced in square root of budget. The total cost of
the union bound is a geometric tail, uniformly even as E grows slowly.
-/

noncomputable section
namespace Bounds.Cap
open Variable Density Real Finset
open scoped Classical

variable {E F L c C : ℝ} {x N : ℕ}

private theorem series (hc : 0<c) (n : ℕ) :
    ∑ j ∈ range n, exp (-c*j) ≤ exp c/(exp c-1) := by
  rw [le_div_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr hc)),sum_mul]
  have h (j : ℕ) : exp (-c*j)*(exp c-1) =
      exp (-c*j)*exp c - exp (-c*(↑(j+1:ℕ):ℝ))*exp c := by
    push_cast
    rw [←exp_add (-c*((j:ℝ)+1)),show -c*((j:ℝ)+1)+c = -c*j by ring]
    ring
  simp_rw [h]
  rw [sum_range_sub' (fun j : ℕ => exp (-c*j)*exp c)]
  simp
  positivity

private theorem grid (hE : 1 ≤ E) (h : E ≤ F) (hl : F ≤ L) :
    ∃ j : ℕ, j < ⌊√L⌋₊+1 ∧ 1 ≤ (√E+j)^2 ∧ (√E+j)^2 ≤ F ∧ F ≤ 4*(√E+j)^2 := by
  let j := ⌊√F-√E⌋₊
  have hj : (j:ℝ) ≤ √F-√E := Nat.floor_le (sub_nonneg.mpr (sqrt_le_sqrt h))
  have hh : √F-√E < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have h₁ : 1 ≤ √E+j := (one_le_sqrt.mpr hE).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have h₂ : 0 ≤ F := (zero_le_one.trans hE).trans h
  have hj' : √F-√E ≤ √L := by linarith only [sqrt_le_sqrt hl,sqrt_nonneg E]
  refine ⟨j,Nat.lt_succ_of_le (Nat.floor_mono hj'),one_le_pow₀ h₁,?_,?_⟩
  · exact (pow_le_pow_left₀ (zero_le_one.trans h₁)
      (show √E+j ≤ √F by linarith only [hj]) 2).trans_eq (sq_sqrt h₂)
  have h₃ : √F ≤ 2*(√E+j) := by linarith only [hh,h₁]
  linarith only [pow_le_pow_left₀ (sqrt_nonneg _) h₃ 2,sq_sqrt h₂]

private theorem twice {X Y L : ℝ} (h : X ≤ 4*Y) (hL : 0 ≤ L) :
    √(X*L) ≤ 2*√(Y*L) := by
  rw [show 2*√(Y*L) = √(4*(Y*L)) by
    rw [sqrt_mul (show (0:ℝ) ≤ 4 by norm_num),show √(4:ℝ) = 2 by
      rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num]]
  exact sqrt_le_sqrt (by linarith only [mul_le_mul_of_nonneg_right h hL])

theorem simultaneous (h : Progress.StrongLaw) :
    ∃ c K : ℝ, 0<c ∧ 0<K ∧ ∀ (N : ℕ) (E : ℝ), 1 ≤ E →
      mass N (fun x => ∃ F : ℝ, E ≤ F ∧ F ≤ log N ∧ ¬ Success F (c*√(F*log x)) x)
        ≤ N*K*exp (-c*√E) := by
  obtain ⟨c,K,hc,hK,hu⟩ := upper h
  have hc' : 0 < exp c-1 := sub_pos.mpr (one_lt_exp_iff.mpr hc)
  refine ⟨c/2,K*(exp c/(exp c-1)),by positivity,by positivity,?_⟩
  intro N E he
  let G (j : ℕ) := (√E+j)^2
  let Q (j x : ℕ) := G j ≤ log N ∧ ¬ Success (G j) (c*√(G j*log N)) x
  have h₁ (j : ℕ) : 1 ≤ G j :=
    one_le_pow₀ ((one_le_sqrt.mpr he).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  apply le_trans (mass_union (H:=⌊√(log N)⌋₊+1) Q ?_)
  · have h₂ (j : ℕ) : mass N (Q j) ≤ N*K*exp (-c*√E)*exp (-c*j) := by
      by_cases h : G j ≤ log N
      · apply le_trans (mass_mono le_rfl
          (Q:=fun x => ¬ Success (G j) (c*√(G j*log N)) x) (fun _ _ hx => hx.2))
        apply (hu N (G j) (h₁ j) h).trans
        unfold G
        rw [sqrt_sq (by positivity),mul_add,exp_add]
        exact le_of_eq (by ring)
      rw [mass_zero (fun _ _ hq => h hq.1)]
      positivity
    let n := ⌊√(log N)⌋₊+1
    calc
      _ ≤ ∑ j ∈ range n, N*K*exp (-c*√E)*exp (-c*j) :=
        sum_le_sum fun j _ => h₂ j
      _ ≤ N*K*exp (-c*√E)*(exp c/(exp c-1)) := by
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left (series hc n) (by positivity)
      _ = N*(K*(exp c/(exp c-1)))*exp (-c*√E) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (by linarith only [mul_nonneg hc.le (sqrt_nonneg E)])) (by positivity)
  intro x hx h
  obtain ⟨F,hf,hl,hs⟩ := h
  obtain ⟨j,hj,_,h₁,h₂⟩ := grid he hf hl
  refine ⟨j,hj,h₁.trans hl,fun p => hs (p.weaken h₁ ?_)⟩
  have hm : log x ≤ log N := by
    by_cases h : 0 < x
    · exact log_le_log (Nat.cast_pos.mpr h) (Nat.cast_le.mpr hx.le)
    rw [Nat.eq_zero_of_le_zero (not_lt.mp h),Nat.cast_zero,log_zero]
    exact log_nat_nonneg _
  have hh := twice h₂ (log_nat_nonneg x)
  have ht := sqrt_le_sqrt (mul_le_mul_of_nonneg_left hm (sq_nonneg (√E+j)))
  change c/2*√(F*log x) ≤ c*√((√E+j)^2*log N)
  linarith only [mul_le_mul_of_nonneg_left hh hc.le,mul_le_mul_of_nonneg_left ht hc.le]

/-- Some admissible solution saves at least c √(F log x), and every
admissible solution saves at most C √(F log x). -/
def Both (c C F : ℝ) (x : ℕ) : Prop :=
  Success F (c*√(F*log x)) x ∧
  ∀ a b e, Trace x a b 1 e → (e:ℝ) ≤ F →
    rate*log x ≤ (a:ℝ)+b+C*√(F*log x)

theorem joint (h : Progress.StrongLaw) :
    ∃ c C K : ℝ, 0<c ∧ 0<C ∧ 0<K ∧ ∀ (N : ℕ) (E : ℝ), 1 ≤ E →
      mass N (fun x => ∃ F : ℝ, E ≤ F ∧ F ≤ log N ∧ ¬ Both c C F x)
        ≤ N*K*exp (-c*√E) := by
  obtain ⟨c,K,hc,hK,hu⟩ := Cap.simultaneous h
  obtain ⟨C,hC,hl⟩ := Variable.simultaneous
  let r := min c 1
  have hr : 0<r := by unfold r; positivity
  refine ⟨r,2*C,K+100000,hr,by positivity,by positivity,?_⟩
  intro N E he
  have hr' : r ≤ c := min_le_left ..
  have h₁ : r*√E ≤ c*√E := mul_le_mul_of_nonneg_right hr' (sqrt_nonneg _)
  have h₂ : r*√E ≤ E := by
    calc
      r*√E ≤ √E := mul_le_of_le_one_left (sqrt_nonneg _) (min_le_right ..)
      _ ≤ E := by
        linarith only [sq_sqrt (zero_le_one.trans he),
          mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr he) (sqrt_nonneg E)]
  have h₃ := hu N E he
  have h₄ := hl N E he
  apply le_trans (mass_mono le_rfl ?_) ((mass_or ..).trans ((add_le_add h₃ h₄).trans ?_))
  swap
  · calc
      _ ≤ N*K*exp (-r*√E)+100000*N*exp (-r*√E) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [h₁])) (by positivity))
          (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [h₂])) (by positivity))
      _ = _ := by ring
  intro x _ hb
  obtain ⟨F,hf,hL,hbad⟩ := hb
  by_cases hs : Success F (c*√(F*log x)) x
  · right
    by_contra ha
    refine hbad ⟨hs.weaken le_rfl (mul_le_mul_of_nonneg_right hr' (sqrt_nonneg _)),?_⟩
    intro a b e p hq
    by_contra! hlt
    have hh : E+e ≤ 4*F := by linarith only [hf,hq,he]
    have ht := twice hh (log_nat_nonneg x)
    exact ha ⟨a,b,e,p,show (a:ℝ)+b+C*√((E+e)*log x) < rate*log x by
      linarith only [hlt,mul_le_mul_of_nonneg_left ht hC.le]⟩
  exact .inl ⟨F,hf,hL,hs⟩

theorem bounds :
    ∃ c C K : ℝ, 0<c ∧ 0<C ∧ 0<K ∧ ∀ (N : ℕ) (E : ℝ), 1 ≤ E →
      mass N (fun x => ∃ F : ℝ, E ≤ F ∧ F ≤ log N ∧ ¬ Both c C F x)
        ≤ N*K*exp (-c*√E) :=
  joint Progress.strong

#print axioms bounds
#print axioms simultaneous
#print axioms joint
end Bounds.Cap
