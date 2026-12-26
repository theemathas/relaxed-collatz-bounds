import Bounds.AggregateRate
import Bounds.BudgetScore
import Bounds.LadderSingle
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A one-exception policy at a variable horizon. Its normalized
up-count deficit has negative mean and uniformly bounded exponential
moments in both directions, hence one common tilt works for all sizes. -/

noncomputable section
namespace Bounds.Variable
open Real Density Finset
open scoped Classical

private theorem diff_exp {d z : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    exp (d*z/2) - exp (-(d*z/2)) ≤ 2*d*exp (z/2) := by
  have hh := convexOn_exp.2 (Set.mem_univ (z/2)) (Set.mem_univ (0:ℝ))
    hd (sub_nonneg.mpr hd') (show d+(1-d)=1 by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one,←mul_div_assoc] at hh
  linarith only [hh,hd,add_one_le_exp (d*z/2),add_one_le_exp (-(d*z/2))]

private theorem exp_pair {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (z : ℝ) :
    exp (d*z) + exp (-(d*z)) - 2 ≤ 4*d^2*(exp z + exp (-z)) := by
  have ht (w : ℝ) (hw : 0 ≤ w) : exp (d*w) + exp (-(d*w)) - 2 ≤ 4*d^2*exp w := by
    have h := pow_le_pow_left₀ (sub_nonneg.mpr (exp_le_exp.mpr
      (show -(d*w/2) ≤ d*w/2 by linarith only [mul_nonneg hd hw]))) (diff_exp hd hd') 2
    rw [sub_sq,mul_pow,←exp_nat_mul,←exp_nat_mul,←exp_nat_mul] at h
    norm_num only [Nat.cast_ofNat] at h
    rw [show 2*(d*w/2)=d*w by ring,show 2* -(d*w/2)= -(d*w) by ring,
        show 2*(w/2)=w by ring,mul_assoc,←exp_add,add_neg_cancel,exp_zero] at h
    linarith only [h]
  rcases le_total 0 z with h|h
  · exact (ht z h).trans (by gcongr; exact le_add_of_nonneg_right (exp_pos _).le)
  have hp := ht (-z) (neg_nonneg.mpr h)
  rw [mul_neg,neg_neg,add_comm] at hp
  exact hp.trans (by gcongr; exact le_add_of_nonneg_left (exp_pos _).le)

private theorem tilt {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (z : ℝ) :
    exp (d*z) ≤ 1+d*z+4*d^2*(exp z + exp (-z)) := by
  linarith only [exp_pair hd hd' z,add_one_le_exp (-(d*z))]

def halfScore : Budget.Score := ⟨1,-1/2,0⟩

theorem half_val {b : ℕ} (P : Budget.Policy b) (x : ℕ) :
    halfScore.val P x = P.a x - (b:ℝ)/2 := by
  simp only [halfScore,Budget.Score.val]
  ring

private def size (m : ℕ) := 340*m^2

private theorem moment_plus {m : ℕ} (hm : 0 < m) {P : Budget.Policy (size m)}
    (hp : ∀ x, P.a x = Single.bestOne (size m) x) :
    halfScore.moment P (1/m) ≤ exp 43 := by
  let b := size m
  let l := (1:ℝ)/m/2
  have h := sum_mgf b 0 1 (by decide) l
  simp only [zero_add,one_mul,mul_pow] at h
  have hmg : avg b (mgf l b) = cosh l ^ b := by
    rw [avg,h,mul_div_cancel_left₀ _ (by positivity)]
  have he : (b:ℝ)*(l^2/2) ≤ 43 := by
    unfold b size l
    push_cast
    field_simp
    nlinarith
  calc
    _ ≤ avg b (mgf l b) := by
      apply avg_mono
      intro x
      rw [half_val,hp,mgf,exp_le_exp]
      unfold l b
      rw [show 2*(ups (size m) x:ℝ) - (size m:ℝ) =
        2*((ups (size m) x:ℝ)-(size m:ℝ)/2) by ring,
        ←mul_assoc,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      gcongr
      exact Single.best_le_ordinary _ _
    _ ≤ exp 43 := by
      rw [hmg]
      apply (pow_le_pow_left₀ (cosh_pos l).le (cosh_le_exp_half_sq l) b).trans
      rw [←exp_nat_mul]
      exact exp_le_exp.mpr he

private theorem moment_minus {m : ℕ} (hm : 0 < m) {P : Budget.Policy (size m)}
    (hp : ∀ x, P.e x ≤ 1) {Q K : ℝ} (hQ : 1 ≤ Q)
    (h : ∀ l : ℝ, 0 < l → ∀ b : ℕ, Aggregate.Estimate b (Q/l) l (K*(1+l^2*b))) :
    halfScore.moment P (-(1/m)) ≤ exp (Q+341*K) := by
  let b := size m
  let l := (1:ℝ)/m
  have hl : 0 < l := by unfold l; positivity
  have ht : 0 ≤ Q/l := div_nonneg (by linarith only [hQ]) hl.le
  have he : l^2*b = 340 := by
    unfold b size l
    push_cast
    field_simp
  calc
    _ ≤ avg b (fun x => exp Q * Aggregate.payoff (Q/l) l 0 b x) := by
      apply avg_mono
      intro x
      rw [half_val,Aggregate.payoff,←exp_add,exp_le_exp]
      have hs : Aggregate.Path 0 x b (P.a x) (P.e x) :=
        ⟨0,x,P.a x,P.y x,by simp [Aggregate.Start],P.path x,by simp⟩
      have h₁ := (Aggregate.cost_le ht le_rfl hs).trans (add_le_add_right
        (mul_le_of_le_one_right ht (show (P.e x:ℝ) ≤ 1 by exact_mod_cast hp x)) _)
      have h₂ := mul_le_mul_of_nonneg_left h₁ hl.le
      rw [mul_add,mul_div_cancel₀ _ hl.ne'] at h₂
      change -l * ((P.a x:ℝ)-b/2) ≤ _
      linarith only [h₂]
    _ ≤ _ := by
      rw [avg_mul]
      refine (mul_le_mul_of_nonneg_left (h l hl b 0 le_rfl zero_lt_one) (exp_pos Q).le).trans ?_
      rw [←exp_add,he]
      exact le_of_eq (by ring_nf)

private theorem tilt_policy {m : ℕ} (hm : 0 < m) {P : Budget.Policy (size m)}
    (hp : ∀ x, P.a x = Single.bestOne (size m) x)
    {d C : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hc : 16*d*C ≤ 1)
    (h : halfScore.moment P (1/m) + halfScore.moment P (-(1/m)) ≤ C) :
    halfScore.moment P (d/m) ≤ exp (-d/4) := by
  have h₀ : 2*Single.V m 0 ≤ size m := by
    unfold size
    nlinarith [Single.V_sum m]
  have h₁ : P.ups ≤ (size m:ℝ)/2-(m:ℝ)/2 := by
    simp only [Budget.Policy.ups,hp]
    exact Single.saving hm h₀
  have h₂ : (1/(m:ℝ))*halfScore.mean P ≤ -(1/2) := by
    simp only [halfScore,Budget.Score.mean]
    rw [one_div,←div_eq_inv_mul,div_le_iff₀ (by positivity : 0 < (m:ℝ))]
    linarith only [h₁]
  let b := size m
  let l := (1:ℝ)/m
  let z := fun x => l*halfScore.val P x
  have hmom : halfScore.moment P (d/m) ≤
      1 + d*(l*halfScore.mean P) +
        4*d^2*(halfScore.moment P l + halfScore.moment P (-l)) := by
    have h₃ := avg_mono b (fun x => tilt hd.le hd' (z x))
    unfold z at h₃
    rw [Aggregate.plus,Aggregate.plus,avg_const,avg_mul,avg_mul,Budget.Score.avg_val,
      avg_mul,Aggregate.plus] at h₃
    simp_rw [← mul_assoc d, show d*l = d/m by unfold l; ring,
      ← neg_mul] at h₃
    rw [←mul_assoc d l,show d*l = d/m by unfold l; ring]
    exact h₃
  apply hmom.trans
  have hd₂ : 4*d^2*C ≤ d/4 := by
    linarith only [mul_le_mul_of_nonneg_left hc hd.le]
  linarith only [add_one_le_exp (-d/4),hd₂,mul_le_mul_of_nonneg_left h₂ hd.le,
    mul_le_mul_of_nonneg_left h (show 0 ≤ 4*d^2 by positivity)]

theorem common_tilt :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ m : ℕ, 0 < m →
      ∃ P : Budget.Policy (340*m^2), (∀ x, P.e x ≤ 1) ∧
        halfScore.moment P (d/m) ≤ exp (-d/4) := by
  obtain ⟨Q,K,hQ,_,law⟩ := Aggregate.uniform
  let C := exp 43 + exp (Q+341*K)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨d,hd,h₁⟩ := exists_between (lt_min zero_lt_one (show 0 < 1/(16*C) by positivity))
  have hd' := (lt_min_iff.mp h₁).1.le
  have hc : 16*d*C ≤ 1 := by
    linarith only [(lt_div_iff₀ (show 0 < 16*C by positivity)).mp (lt_min_iff.mp h₁).2]
  refine ⟨d,hd,hd',fun m hm => ?_⟩
  obtain ⟨P,hp,he⟩ := Single.best_policy (size m)
  exact ⟨P,he,tilt_policy hm hp hd hd' hc
    (add_le_add (moment_plus hm hp) (moment_minus hm he hQ law))⟩

end Bounds.Variable
