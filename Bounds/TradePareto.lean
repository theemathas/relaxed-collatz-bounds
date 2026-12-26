import Bounds.TradeCharge

/-! Every Pareto efficient trace is within a universal additive constant of
all four separate minima for its actual exception budget. -/
noncomputable section
namespace Bounds.Trade
open Density Real

variable {x y a b e i j f K : ℕ}

theorem reduce (p : Trace x a b y e) :
    ∃ i j f, Trace x i j y f ∧ Efficient x i j y f ∧
      i ≤ a ∧ j ≤ b ∧ f ≤ e ∧ 2*i+b ≤ 2*a+j := by
  let P := fun i j f => Trace x i j y f ∧ i ≤ a ∧ j ≤ b ∧ f ≤ e ∧ 2*i+b ≤ 2*a+j
  have hs : ∃ i j f, P i j f := ⟨a,b,e,p,le_rfl,le_rfl,le_rfl,le_rfl⟩
  obtain ⟨i,j,f,⟨q,hi,hj,hf,hc⟩,h⟩ := choose_length hs
  refine ⟨i,j,f,q,?_,hi,hj,hf,hc⟩
  intro u v w t hw hu hv ht
  exact h _ _ _ ⟨t,hu.trans hi,hv.trans hj,hw.trans hf,by omega⟩

private theorem compare (hx : 0 < x) (hk : LocalBudget K)
    (p : Trace x a b y e) (hp : Efficient x a b y e)
    (q : Trace x i j y f) (hq : Efficient x i j y f) (hf : f ≤ e) :
    ((a:ℝ)-i)*log (4/3) ≤ 2*total K ∧ ((b:ℝ)-j)*log (4/3) ≤ 2*total K := by
  have lp := loss_le p hx hp hk
  have lq := loss_le q hx hq hk
  have np := loss_nonneg p hx
  have nq := loss_nonneg q hx
  by_cases hh : 2*a+j ≤ 2*i+b
  · obtain ⟨h₁,h₂⟩ := count_gap hx q hh
    exact ⟨h₁.trans (lp.trans (by linarith)),h₂.trans (by linarith)⟩
  have alt : a ≤ i ∨ b ≤ j := by
    by_contra! h
    have := hp i j f q hf (by omega) (by omega) (by omega)
    omega
  have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h₃ : 0 ≤ log 3 := log_nonneg (by norm_num)
  have hm : log (4/3) ≤ log 2 := log_le_log (by norm_num) (by norm_num)
  have hn : log (4/3) ≤ log 3 := log_le_log (by norm_num) (by norm_num)
  unfold loss at lp lq np nq
  constructor
  · by_cases hi : a ≤ i
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        (show (a:ℝ) ≤ i by exact_mod_cast hi)) delta_pos.le).trans (by have := total_pos K; positivity)
    have ha : 0 ≤ (a:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast (not_le.mp hi).le)
    have hb : (b:ℝ) ≤ j := by exact_mod_cast alt.resolve_left hi
    apply (mul_le_mul_of_nonneg_left hn ha).trans
    linarith only [mul_le_mul_of_nonneg_right hb h₂,lq,np,total_pos K]
  · by_cases hj : b ≤ j
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hj))
        delta_pos.le).trans (by have := total_pos K; positivity)
    have hb : 0 ≤ (b:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast (not_le.mp hj).le)
    have ha : (a:ℝ) ≤ i := by exact_mod_cast alt.resolve_right hj
    apply (mul_le_mul_of_nonneg_left hm hb).trans
    linarith only [mul_le_mul_of_nonneg_right ha h₃,lp,nq,total_pos K]

theorem pareto :
    ∃ C : ℕ, ∀ {x a b y e i j f : ℕ}, 0 < x →
      Trace x a b y e → Efficient x a b y e → Trace x i j y f → f ≤ e →
      a ≤ i+C ∧ b ≤ j+C ∧ a+b ≤ i+j+C ∧ 2*a+j ≤ 2*i+b+C := by
  obtain ⟨K,hk⟩ := local_budget
  obtain ⟨C,hC⟩ := exists_nat_gt (2*total K / log (4/3))
  have ht := (div_lt_iff₀ delta_pos).mp hC
  refine ⟨3*C,?_⟩
  intro x a b y e i j f hx p hp q hf
  obtain ⟨u,v,w,t,ho,hu,hv,hw,hm⟩ := reduce q
  obtain ⟨h₁,h₂⟩ := compare hx hk p hp t ho (hw.trans hf)
  have ha : (a:ℝ)-u ≤ C := le_of_mul_le_mul_right (h₁.trans ht.le) delta_pos
  have hb : (b:ℝ)-v ≤ C := le_of_mul_le_mul_right (h₂.trans ht.le) delta_pos
  have ha' : a ≤ C+u := by exact_mod_cast sub_le_iff_le_add.mp ha
  have hb' : b ≤ C+v := by exact_mod_cast sub_le_iff_le_add.mp hb
  by_cases hc : 2*a+v ≤ 2*u+b
  · omega
  have hv' : v ≤ C+b := by
    have h := (count_gap hx p (le_of_not_ge hc)).2
    have h'' : (v:ℝ)-b ≤ C := le_of_mul_le_mul_right
      (by linarith only [h,loss_le t hx ho hk,ht]) delta_pos
    exact_mod_cast sub_le_iff_le_add.mp h''
  omega

end Bounds.Trade
