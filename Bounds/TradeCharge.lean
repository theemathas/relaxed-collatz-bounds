import Bounds.TradeMinimum

/-! Uniform comparison between minimizing signed charge and minimizing
single operations. Neither the feasible exception budget nor the target
enters the additive constant. -/
noncomputable section
namespace Bounds.Trade
open Density Real Filter
variable {x a b y e E i j f K : ℕ}

private theorem delta : log (4/3) = 2*log 2 - log 3 := by
  rw [log_div (by norm_num) (by norm_num),show (4:ℝ)=2*2 by norm_num,
    log_mul (by norm_num) (by norm_num)]
  ring

theorem delta_pos : 0 < log (4/3) := log_pos (by norm_num)

/-- The defect in this linear relation is precisely three times the
sum of the logarithmic errors along the word. -/
theorem identity (x a b y : ℕ) :
    ((a:ℝ)+b)*log (4/3) - (3*(log x-log y)+(log 2+log 3)*(2*a-b)) = 3*loss x a b y := by
  rw [delta]
  unfold loss
  ring

theorem count_gap (hx : 0 < x) (q : Trace x i j y f) (hp : 2*a+j ≤ 2*i+b) :
    ((a:ℝ)-i)*log (4/3) ≤ loss x a b y ∧
    ((b:ℝ)-j)*log (4/3) ≤ 2*loss x a b y := by
  have ht : 2*(a:ℝ)+j ≤ 2*i+b := by exact_mod_cast hp
  have h := loss_nonneg q hx
  unfold loss at h ⊢
  rw [delta]
  constructor
  · linarith only [h,mul_le_mul_of_nonneg_right ht (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  linarith only [h,mul_le_mul_of_nonneg_right ht (log_nonneg (by norm_num : (1:ℝ) ≤ 3))]

theorem cost_le (hx : 0 < x) (p : MinCharge x y E a b e)
    (l : MinLength x y E i j f) :
    0 ≤ ((i:ℝ)+j)*log (4/3) - (3*(log x-log y)+(log 2+log 3)*(2*a-b)) := by
  have hq := p.2.2 i j f l.1 l.2.1
  have h : 2*(a:ℝ)+j ≤ 2*i+b := by exact_mod_cast hq
  have hs : 0 ≤ log 2 + log 3 :=
    add_nonneg (log_nonneg (by norm_num)) (log_nonneg (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left h hs,identity x i j y,loss_nonneg l.1 hx]

theorem cost_formula :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y E a b e i j f : ℕ}, 0 < x →
      MinCharge x y E a b e → MinLength x y E i j f →
        let gap := ((i:ℝ)+j)*log (4/3) - (3*(log x-log y)+(log 2+log 3)*(2*a-b))
        0 ≤ gap ∧ gap ≤ C := by
  obtain ⟨K,hk⟩ := local_budget
  refine ⟨3*total K,mul_pos (by norm_num) (total_pos _),?_⟩
  intro x y E a b e i j f hx p l
  refine ⟨cost_le hx p l,?_⟩
  obtain ⟨u,v,w,q,hq⟩ := min_charge hx (y:=y) (E:=E) ⟨_,_,_,p.1,p.2.1⟩
  have he : 2*(a:ℝ)+v=2*u+b := by
    exact_mod_cast (le_antisymm (p.2.2 u v w q.1 q.2.1) (q.2.2 a b e p.1 p.2.1))
  have he' : (2:ℝ)*a-b=2*u-v := by linarith
  have hl : (i:ℝ)+j ≤ u+v := by exact_mod_cast l.2.2 u v w q.1 q.2.1
  rw [he']
  linarith only [mul_le_mul_of_nonneg_right hl delta_pos.le,identity x u v y,loss_le q.1 hx hq hk]

/-- One minimum-charge witness simultaneously gets within a bounded
number of all separate minima of ups, downs and length. -/
theorem simultaneous :
    ∃ C : ℕ, ∀ x y E, 0 < x → Feasible x y E →
      ∃ a b e, MinCharge x y E a b e ∧
        ∀ i j f, Trace x i j y f → f ≤ E → a ≤ i+C ∧ b ≤ j+C ∧ a+b ≤ i+j+C := by
  obtain ⟨K,hk⟩ := local_budget
  obtain ⟨C,hC⟩ := exists_nat_gt (total K / log (4/3))
  have hC' := (div_lt_iff₀ delta_pos).mp hC
  refine ⟨3*C,?_⟩
  intro x y E hx hf
  obtain ⟨a,b,e,p,hp⟩ := min_charge hx hf
  refine ⟨_,_,_,p,?_⟩
  intro i j f q he
  obtain ⟨h₁,h₂⟩ := count_gap hx q (p.2.2 i j f q he)
  have h := loss_le p.1 hx hp hk
  have ha : (a:ℝ)-i ≤ C := le_of_mul_le_mul_right (by linarith only [h₁,h,hC']) delta_pos
  have hb : (b:ℝ)-j ≤ 2*C := le_of_mul_le_mul_right (by linarith only [h₂,h,hC']) delta_pos
  have ha' : a ≤ C+i := by exact_mod_cast sub_le_iff_le_add.mp ha
  have hb' : b ≤ 2*C+j := by exact_mod_cast sub_le_iff_le_add.mp hb
  omega


/-- Away from a fixed finite set there is no additive loss at all.
It suffices that a single efficient minimum-charge witness stay high.
The comparison paths can visit any states. -/
theorem exact_above :
    ∃ H : ℕ, ∀ {x y E a b e : ℕ} {d : Record}, 0 < x →
      MinCharge x y E a b e → Efficient x a b y e → Route d x a b y e →
      (∀ t < a+b, 2^H ≤ d.val t) →
        ∀ i j f, Trace x i j y f → f ≤ E → a ≤ i ∧ b ≤ j := by
  obtain ⟨K,hk⟩ := local_budget
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one decay_pos.le decay_lt).const_mul
    (2*total K)
  rw [mul_zero] at ht
  obtain ⟨H,hH⟩ := (ht.eventually (gt_mem_nhds delta_pos)).exists
  refine ⟨H,?_⟩
  intro x y E a b e d hx p hp r high i j f q he
  obtain ⟨h₁,h₂⟩ := count_gap hx q (p.2.2 i j f q he)
  have h := r.loss_le hx hp hk high
  change 2*total K*decay^H < log (4/3) at hH
  constructor
  · by_contra! bad
    have h₃ : (i:ℝ)+1 ≤ a := by exact_mod_cast bad
    have h₄ : 1 ≤ (a:ℝ)-i := by linarith
    linarith only [h,h₁,hH,delta_pos,mul_le_mul_of_nonneg_right h₄ delta_pos.le]
  · by_contra! bad
    have h₃ : (j:ℝ)+1 ≤ b := by exact_mod_cast bad
    have h₄ : 1 ≤ (b:ℝ)-j := by linarith
    linarith only [h,h₂,hH,mul_le_mul_of_nonneg_right h₄ delta_pos.le]

end Bounds.Trade
