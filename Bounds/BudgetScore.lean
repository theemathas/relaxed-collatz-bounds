import Bounds.BudgetPolicy

/-! A linear score with negative expectation is positive with
exponentially small probability on a repeated policy. -/

noncomputable section
namespace Bounds.Budget
open Density Real Finset Filter
open scoped Classical Topology

structure Score where
  u : ℝ
  d : ℝ
  v : ℝ

namespace Score
variable {b c : ℕ}

def val (S : Score) (P : Policy b) (x : ℕ) := S.u*P.a x + S.d*b + S.v*P.e x

def mean (S : Score) (P : Policy b) := S.u*P.ups + S.d*b + S.v*P.exc

def moment (S : Score) (P : Policy b) (t : ℝ) :=
  avg b (fun x => exp (t*S.val P x))

theorem val_mod (S : Score) (P : Policy b) (x : ℕ) :
    S.val P (x%2^b) = S.val P x := by rw [val,val,P.mod_a,P.mod_e]

theorem val_append (S : Score) (P : Policy b) (Q : Policy c) (x : ℕ) :
    S.val (P.append Q) x = S.val P x + S.val Q (P.y x) := by
  simp only [val,Policy.append,Nat.cast_add]
  ring

theorem avg_val (S : Score) (P : Policy b) : avg b (S.val P) = S.mean P := by
  have h (k : ℕ) (u v : ℕ → ℝ) :
      avg k (fun x => u x + v x) = avg k u + avg k v := by
    rw [avg,avg,avg,sum_add_distrib,add_div]
  unfold val mean
  rw [h,h,avg_const,avg_mul,avg_mul]
  rfl

theorem product (S : Score) (P : Policy b) (Q : Policy c) (t : ℝ) :
    S.moment (P.append Q) t = S.moment P t * S.moment Q t := by
  unfold moment
  simp_rw [val_append,mul_add,exp_add]
  apply P.fresh (c:=c) (f:=fun x => exp (t*S.val P x)) (g:=fun x => exp (t*S.val Q x))
  · intro i j
    simp only [val,P.lift_a,P.lift_e]
  intro x
  rw [val_mod]

theorem copies (S : Score) (P : Policy b) (n : ℕ) (t : ℝ) :
    S.moment (P.copies n) t = S.moment P t ^ n := by
  induction n with
  | zero => simp [Policy.copies,moment,val,Policy.zero,avg_const]
  | succ n ih => rw [Policy.copies,product,ih,pow_succ]

theorem derivative (S : Score) (P : Policy b) :
    HasDerivAt (S.moment P) (S.mean P) 0 := by
  have h (x : ℕ) : HasDerivAt (fun t : ℝ => exp (t*S.val P x)) (S.val P x) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (S.val P x)).exp
  rw [←avg_val]
  exact (HasDerivAt.fun_sum (u:=range (2^b)) (fun x _ => h x)).div_const ((2:ℝ)^b)

theorem rate {S : Score} {P : Policy b} (h : S.mean P < 0) :
    ∃ t d : ℝ, 0 < t ∧ 0 < d ∧ S.moment P t ≤ exp (-d) := by
  have h₀ : S.moment P 0 = 1 := by simp [moment,avg_const]
  have h' := (S.derivative P).tendsto_slope_zero_right.eventually (gt_mem_nhds h)
  obtain ⟨t,ht,ha⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and h').exists
  rw [zero_add,h₀,smul_eq_mul,inv_mul_lt_iff₀ ht] at ha
  exact ⟨t,1-S.moment P t,ht,by linarith,by linarith only [add_one_le_exp (-(1-S.moment P t))]⟩

theorem upper {S : Score} {P : Policy b} (h : S.mean P < 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ n M : ℕ,
      mass M (fun x => 0 < S.val (P.copies n) x) ≤ ((M:ℝ)+2^(b*n))*exp (-d*n) := by
  obtain ⟨t,d,ht,hd,hm⟩ := rate h
  refine ⟨d,hd,fun n M => ?_⟩
  let Q := P.copies n
  have he : S.moment Q t ≤ exp (-d*n) := by
    rw [show Q=P.copies n by rfl,copies,mul_comm (-d),exp_nat_mul]
    exact pow_le_pow_left₀ (by unfold moment avg; positivity) hm n
  have hg (g : ℕ) : mass (2^(b*n)) (fun i => 0 < S.val Q (g+i)) ≤
      (↑(2^(b*n):ℕ):ℝ)*exp (-d*n) := by
    have hf (x : ℕ) : exp (t*S.val Q (x%2^(b*n))) = exp (t*S.val Q x) :=
      by rw [val_mod]
    have hs := sum_odd (fun x => exp (t*S.val Q x)) hf g 1 (by decide)
    simp only [one_mul] at hs
    have htilt := mass_tilt (N:=2^(b*n)) (P:=fun i => 0 < S.val Q (g+i)) (w:=1)
      (fun i => exp (t*S.val Q (g+i))) (fun _ => (exp_pos _).le)
      (fun _ _ hi => one_le_exp (mul_nonneg ht.le hi.le))
    rw [mul_one,hs] at htilt
    unfold moment avg at he
    push_cast
    exact htilt.trans (by simpa only [mul_comm] using (div_le_iff₀ (by positivity)).mp he)
  simpa using mass_complete (N:=M) (by positivity : 0 < 2^(b*n)) (exp_pos (-d*n)).le hg

end Score
end Bounds.Budget
