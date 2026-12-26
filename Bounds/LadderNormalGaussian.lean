import Bounds.LadderNormalAll
import Bounds.LadderNormalCLT

/-!
# Gaussian limit for the physical time of a fixed policy

The time of the ordinary prefix and the total time have the same
Gaussian characteristic-function limit. Its variance is twice V.
-/

noncomputable section
namespace Bounds.Normal
open Real Finset Variable Plan Filter
open scoped Classical Topology

theorem root_log : Tendsto (fun N : ℕ => √(log N)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop
    (R:=ℝ))).eventually (eventually_ge_atTop (b^2))] with N h
  exact (le_abs_self b).trans ((Real.sqrt_sq_eq_abs b).symm.trans_le (Real.sqrt_le_sqrt h))

theorem rescaled (θ : ℝ) (f : ℕ → ℕ) {N : ℕ} (hn : 0<log N)
    {t : ℝ} (ht : t=θ/√(log N)) :
    dist ((∑ x ∈ range N, Complex.exp (((θ*((f x:ℝ)-rate*log N)/√(log N):ℝ):ℂ)*Complex.I)) /
      (N:ℂ)) ((exp (-V*θ^2):ℝ):ℂ) = ‖mean f N t-model (log N) t‖ := by
  have hh (x : ℕ) :
      Complex.exp (((θ*((f x:ℝ)-rate*log N)/√(log N):ℝ):ℂ)*Complex.I) =
        phase t (f x)*phase t (-(rate*log N)) := by
    rw [←phase_sub,phase,ht]
    congr 3
    ring
  have hd : t^2*log N=θ^2 := by
    rw [ht,div_pow,Real.sq_sqrt hn.le,div_mul_cancel₀ _ hn.ne']
  have hm : model (log N) t * phase t (-(rate*log N)) = ((exp (-V*θ^2):ℝ):ℂ) := by
    rw [model,mul_right_comm,←phase_add,add_neg_cancel,
      show phase t 0=1 by simp [phase],one_mul,damp,←hd]
    congr 2
    ring
  simp_rw [hh]
  rw [←sum_mul, mul_div_right_comm, ←hm, dist_eq_norm, ←sub_mul, norm_mul,modulus,mul_one]
  rfl

theorem central {f : ℕ → ℕ} (h : Local f) : CLT f := by
  intro θ
  have ht : Tendsto (fun N : ℕ => θ/√(log N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop root_log
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let η := δ/(2*(1+θ^2))
  have hη : 0<η := by unfold η; positivity
  filter_upwards [ht.eventually (h η hη),eventually_ge_atTop 2] with N hn h₂
  have hl : 0<log N := log_pos (by exact_mod_cast (show 1<N by omega))
  rw [rescaled θ f hl rfl]
  apply lt_of_le_of_lt (hn N (by omega))
  rw [div_pow,Real.sq_sqrt hl.le,div_mul_cancel₀ _ hl.ne']
  have he : η*(1+θ^2) = δ/2 := by unfold η; field_simp
  exact he.trans_lt (half_lt_self hδ)

theorem score_clt {R : ℕ} (hr : 1≤R) : CLT (score R) := central (local_score hr)

theorem gaussian : ∃ R C, 0<R ∧ 0<C ∧ Policy R C ∧
    CLT (clock R) ∧ CLT (duration R) := by
  obtain ⟨R,hr,p⟩ := pays
  obtain ⟨C,hc,h⟩ := policy R hr p
  have hp : 1≤2*R := by omega
  have hd : ∀ x, duration (2*R) x ≤ score (2*R) x := fun x => (compare p x).1
  have hq : ∀ x, clock (2*R) x ≤ score (2*R) x :=
    fun x => le_trans (Nat.le_add_right ..) (hd x)
  exact ⟨_,_,hp,hc,h,central (local_of_le hp hq hc (fun n => (h n).1)),
    central (local_of_le hp hd hc (fun n => (h n).2.1))⟩

#print axioms score_clt
#print axioms gaussian
end Bounds.Normal
