import Bounds.AggregateSum

/-! A moment estimate for the parent at price t from child estimates
at reduced prices. The e = 0 optimum uses the ordinary family input. -/

noncomputable section
namespace Bounds.Aggregate
open Density Real Finset
open scoped Classical

variable {t l w δ C N : ℝ} {x a y b e : ℕ}

theorem ordinary_ups (p : Trace x a b y e) (he : e = 0) : ups b x ≤ a := by
  induction p with
  | nil => exact le_rfl
  | @up x a b y e p ih =>
    have h : x%2 ≠ 0 := by intro hx; simp [hx] at he
    have h' := ih (by simpa [h] using he)
    cases b with
    | zero => exact Nat.zero_le _
    | succ b =>
      rw [ups,if_pos (by omega)] at h'
      rw [ups,if_neg h]
      exact Nat.succ_le_succ h'
  | @down x a b y e p ih =>
    rw [ups,if_pos (by omega),Nat.mul_div_cancel_left _ (by decide)]
    exact ih he

def ordinary (t l w : ℝ) (b x : ℕ) :=
  if ∃ n : ℕ, Path w x b n 0 ∧ cost t w x b = n then payoff t l w b x else 0

theorem ordinary_nonneg (t l w : ℝ) (b x : ℕ) : 0 ≤ ordinary t l w b x := by
  unfold ordinary
  split
  · exact (payoff_pos ..).le
  exact le_rfl

theorem avg_ordinary (hF : Family C) (t : ℝ) (hw : 0 ≤ w) (hw' : w < 1)
    (hl : 0 < l) (b : ℕ) : avg b (ordinary t l w b) ≤ exp (C*(1+l^2*b)) := by
  apply hF b w l hw hw' hl
  intro x
  unfold ordinary
  split
  next h =>
    obtain ⟨n,⟨a,y,u,z,s,p,rfl⟩,hc⟩ := h
    refine ⟨a,y,s.1,s.2,?_⟩
    rw [payoff,exp_le_exp,hc,Nat.cast_add]
    apply mul_le_mul_of_nonneg_left _ hl.le
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr (ordinary_ups p rfl)]
  exact ⟨_,_,(base hw x).1,(base hw x).2,(exp_pos _).le⟩

theorem payoff_bound {T U : ℕ → ℝ}
    (hb : 1000 ≤ b) (ht : 0 ≤ t) (hl : 0 < l) (hd : 0 < δ) (hw : 0 ≤ w)
    (hc : ∀ j ∈ middle b, Child t l δ T U j) (x : ℕ) :
    payoff t l w b x ≤ 1+ordinary t l w b x + (100/(b:ℝ))*pile T l w δ b x := by
  have h₀ := ordinary_nonneg t l w b x
  have h₁ := mul_nonneg (by positivity : 0 ≤ 100/(b:ℝ)) (pile_nonneg T l w δ b x)
  by_cases h : (b:ℝ)/2 ≤ cost t w x b
  · have hs : payoff t l w b x ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hl.le (sub_nonpos.mpr h))
    linarith only [hs,h₀,h₁]
  obtain ⟨n,e,path,hp⟩ := attained t hw x b
  by_cases he : e = 0
  · subst e
    have hh : ∃ n : ℕ, Path w x b n 0 ∧ cost t w x b = n := ⟨n,path,by simpa using hp⟩
    rw [ordinary,if_pos hh]
    linarith only [h₁]
  obtain ⟨a,y,u,z,s,p,rfl⟩ := path
  rw [Nat.cast_add] at hp
  have hu : 2*u ≤ b := by
    exact_mod_cast (show 2*(u:ℝ) ≤ b by
      linarith only [hp,h,Nat.cast_nonneg (α:=ℝ) a,mul_nonneg ht (Nat.cast_nonneg e)])
  have hs := paid hb hl hd hw s p (Nat.pos_of_ne_zero he) hu hp hc
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have h₂ : payoff t l w b x ≤ 100/(b:ℝ)*pile T l w δ b x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hb',mul_comm]
    exact hs
  linarith only [h₀,h₂]

theorem plus (b : ℕ) (f g : ℕ → ℝ) :
    avg b (fun x => f x + g x) = avg b f + avg b g := by
  unfold avg
  rw [sum_add_distrib,add_div]

theorem allowance {a N : ℝ} (ha : 0 ≤ a) (h : a+200 ≤ N) :
    1+exp a+100*exp (N-200) ≤ exp N := by
  have h₁ := exp_le_exp.mpr (show a ≤ N-200 by linarith)
  have h₂ := one_le_exp_iff.mpr ha
  have h₃ := mul_le_mul_of_nonneg_right (add_one_le_exp 200) (exp_pos (N-200)).le
  rw [←exp_add,show (200:ℝ)+(N-200) = N by ring] at h₃
  linarith only [h₁,h₂,h₃]

theorem step {T U : ℕ → ℝ} (hF : Family C) (hC : 1 ≤ C)
    (hb : 1000 ≤ b) (ht : 0 ≤ t) (hl : 0 < l) (hd : 0 < δ)
    (hN : C*(1+l^2*b)+200 ≤ N)
    (hc : ∀ j ∈ middle b, Child t l δ T U j)
    (h : ∀ j ∈ middle b, exp (U j+U (b-j)) ≤ δ*exp (N-200)) :
    Estimate b t l N := by
  intro w hw hw'
  apply le_trans (avg_mono b (payoff_bound hb ht hl hd hw hc))
  rw [plus,plus,avg_const,avg_mul]
  apply le_trans _ (allowance (by have : 0 ≤ C := by linarith
                                  positivity) hN)
  refine add_le_add (add_le_add_right (avg_ordinary hF t hw hw' hl b) 1) ?_
  apply le_trans (mul_le_mul_of_nonneg_left
    (avg_pile hw hw' hd (exp_pos _).le hc h) (by positivity : 0 ≤ 100/(b:ℝ)))
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  rw [←mul_assoc,div_mul_cancel₀ _ hb'.ne']

end Bounds.Aggregate
