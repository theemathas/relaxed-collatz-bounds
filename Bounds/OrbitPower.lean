import Bounds.OrbitLevel
import Bounds.OrbitFinish
import Bounds.LogBound

/-! A stretched exponential moment with the logarithmic correction
from the uniform bound on the number of single operations. -/

noncomputable section
namespace Bounds.Resample
open Real Density Finset

variable {C D : ℝ} {x n R : ℕ} {f g : ℕ → ℝ}

/-- Length transform for the stretched exponential. -/
def stretch (R : ℕ) := √((R:ℝ)*log (2+R:ℝ))

theorem ExpMoment.mono (h : ExpMoment f)
    (hl : ∀ x : ℕ, 0 < x → g x ≤ f x) : ExpMoment g := by
  obtain ⟨c,K,hc,hK,hu⟩ := h
  refine ⟨_,_,hc,hK,fun N => le_trans (sum_le_sum fun x hx => ?_) (hu N)⟩
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hl x (mem_Icc.mp hx).1) hc.le)

theorem ExpMoment.affine (h : ExpMoment f) (hd : 0 < D)
    (hl : ∀ x : ℕ, 0 < x → g x ≤ D * (f x + 2)) : ExpMoment g := by
  obtain ⟨c,K,hc,hK,hu⟩ := h
  refine ⟨c/D,exp (2*c)*K,by positivity,by positivity,fun N => ?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu N) (exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [←exp_add,exp_le_exp]
  apply (mul_le_mul_of_nonneg_left (hl x (mem_Icc.mp hx).1)
    (by positivity : 0 ≤ c/D)).trans
  field_simp
  exact le_of_eq (by ring)

theorem stretch_mono (h : R ≤ n) : stretch R ≤ stretch n := by
  apply sqrt_le_sqrt
  exact mul_le_mul (Nat.cast_le.mpr h) (log_le_log (by positivity) (by gcongr))
    (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) R])) (by positivity)

private theorem stretch_bound {K : ℕ} (h : 2 ≤ n)
    (hp : (1+Nat.log 2 n)*R ≤ K*n^2) :
    stretch R ≤ √((K:ℝ)*(K+4:ℝ))*n := by
  let m := Nat.log 2 n
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn' : 0 < (n:ℝ) := by linarith only [hn]
  have hm : log n ≤ 1+(m:ℝ) := by
    have ht := log_le_log hn'
      (show (n:ℝ) ≤ 2^(m+1) by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le)
    rw [log_pow,Nat.cast_succ] at ht
    have h₂ : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [ht,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (m:ℝ)+1)]
  have hp' : (1+(m:ℝ))*R ≤ K*(n:ℝ)^2 := by exact_mod_cast hp
  have hr : 2+(R:ℝ) ≤ (2+(K:ℝ))*n^2 := by
    linarith only [hp',one_le_pow₀ hn (n:=2),
      show 0 ≤ (m:ℝ)*R by positivity]
  have hl : log (2+(R:ℝ)) ≤ (K+4:ℝ)*(1+(m:ℝ)) := by
    have h₁ := log_le_log (by positivity) hr
    rw [log_mul (by positivity) (by positivity),log_pow] at h₁
    push_cast at h₁
    linarith only [h₁,hm,log_le_sub_one_of_pos (by positivity : (0:ℝ)<2+K),
      Nat.cast_nonneg (α:=ℝ) m,show 0 ≤ (K:ℝ)*m by positivity]
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) R),
    mul_le_mul_of_nonneg_left hp' (by positivity : (0:ℝ) ≤ K+4)]

private theorem suffix_bound (hc : benchmark < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℕ, 0 < x →
      stretch (suffix C x) ≤ D*((level C x:ℝ)+2) := by
  obtain ⟨K,hK⟩ := steps_log_saving
  refine ⟨√(((K+1:ℕ):ℝ)*(((K+1:ℕ):ℝ)+4)),by positivity,fun x hx => ?_⟩
  obtain ⟨t,hl,hu,hz⟩ := level_spec hc x
  obtain ⟨a,b,q,rfl⟩ := ordinary_trace x t
  have hh : 2^level C x < 2^(level C x+2+1) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr (by omega)
  obtain ⟨R,p,hp⟩ := hK (level C x+2) _ 1 (by omega) (q.pos hx)
    (Nat.coprime_one_left _) (hz.trans_lt hh) (by
      exact one_lt_pow₀ (by decide) (by omega))
  obtain ⟨i,j,r,he⟩ := steps_runs p
  obtain ⟨e,r⟩ := trace_of_runs r
  push_cast at hl hu
  have hs : suffix C x ≤ R := Ends.short ⟨_,_,_,_,_,_,q,r,hl,hu,he⟩
  have hb := stretch_bound (show 2 ≤ level C x+2 by omega)
    (hp.trans (Nat.mul_le_mul_right _ (Nat.le_succ K)))
  rw [Nat.cast_add (level C x),Nat.cast_ofNat] at hb
  exact (stretch_mono hs).trans hb

theorem suffix_power (hc : benchmark < C) (h : OddPower C) :
    ExpMoment (fun x => stretch (suffix C x)) := by
  obtain ⟨D,hD,hu⟩ := suffix_bound hc
  exact (level_power hc h).affine hD hu

theorem exception_power (hc : benchmark < C) (h : OddPower C) :
    ExpMoment (fun x => stretch (exceptions x)) :=
  (suffix_power hc h).mono fun _ hx => stretch_mono (suffix_bounds hc hx).1

#print axioms suffix_power
#print axioms exception_power

end Bounds.Resample
