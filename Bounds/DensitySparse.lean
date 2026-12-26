import Bounds.DensityCheap

/-! Matching lower coefficient under a sparse exception budget. -/

noncomputable section
namespace Bounds.Density
open RelaxedCollatz Real Finset Filter
open scoped Classical Topology

/-- Infinite penalty forces the ordinary shortcut. The limiting
log moment is the one of a fair bit. -/
theorem logZ_limit (t : ℝ) :
    Tendsto (fun v => logZ t v) atTop (𝓝 (log ((1+exp (-t))/2))) := by
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_const_nhds
    (x := 2*t) |>.add_atTop (tendsto_id (α := ℝ) (x := atTop)))
  have ha : Tendsto (fun v => partition t v) atTop (𝓝 (1+exp (-t))) := by
    unfold partition
    simpa [Function.comp_def] using (tendsto_const_nhds (x := 1+exp (-t))).div
      ((tendsto_const_nhds (x := (1:ℝ))).sub ht) (by norm_num : (1:ℝ)-0 ≠ 0)
  exact (ha.div_const 2).log (by positivity)

theorem sparse_moment {p : ℝ} (hp : p < 1/2) :
    ∃ t v : ℝ, 0 < t ∧ 0 < v ∧ t*p+logZ t v < 0 := by
  let s := 1-2*p
  have hs : 0 < s := by unfold s; linarith
  have h0 : log ((1+exp (-(2*s)))/2) < -(2*s*p) := by
    have he : (1+exp (-(2*s)))/2 = exp (-s)*cosh s := by
      rw [cosh_eq,mul_div_assoc',mul_add,← exp_add,← exp_add]
      rw [neg_add_cancel,exp_zero,show -s+-s=-(2*s) by ring]
    rw [he]
    apply (log_lt_iff_lt_exp (mul_pos (exp_pos _) (cosh_pos _))).mpr
    apply (mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq s) (exp_pos (-s)).le).trans_lt
    rw [← exp_add,exp_lt_exp]
    have e : -s+s^2/2+2*s*p = -s^2/2 := by unfold s; ring
    linarith only [e,sq_pos_of_pos hs]
  obtain ⟨v,hv,h⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((logZ_limit (2*s)).eventually (gt_mem_nhds h0))).exists
  exact ⟨2*s,v,by positivity,hv,by linarith⟩

theorem sparse_parameters {L : ℝ} (hl : 0 < L) (hb : L < benchmark) :
    ∃ p : ℝ, 0 ≤ p ∧ p < 1/2 ∧ 0 < drift p ∧ L*drift p < 1+p := by
  have h3 := log_pos (by norm_num : (1:ℝ)<3)
  have h4 := log_pos (by norm_num : (1:ℝ)<4/3)
  have hh : L*log (4/3) < 3 := (lt_div_iff₀ h4).mp hb
  have h0 : 0 < 1+L*log 3 := by positivity
  have h1 : 0 < (3-L*log (4/3))/(1+L*log 3) := div_pos (by linarith) h0
  obtain ⟨s,hs,h⟩ := exists_between (lt_min zero_lt_one h1)
  have h2 := (lt_div_iff₀ h0).mp (lt_of_lt_of_le h (min_le_right _ _))
  have hs' := lt_of_lt_of_le h (min_le_left _ _)
  rw [log_four_thirds] at h2 h4
  refine ⟨(1-s)/2,by linarith,by linarith,?_,?_⟩ <;> unfold drift
  · linarith only [mul_pos hs h3,h4]
  linarith only [h2]

theorem rare_empty {k : ℕ} {P : ℕ → Prop} (hp : ∀ x, ¬ P x) : Rare k P := by
  refine ⟨1,zero_lt_one,.of_forall ?_⟩
  intro N
  rw [mass_zero (fun x _ => hp x)]
  positivity

/-- Improving on the ordinary coefficient by any fixed amount requires
linearly many exceptions in log x, wherever they are placed. In the
exceptional-set estimate Rare 1 means at most N^(1-c) for some c>0. -/
theorem sparse_lower {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ Rare 1 (fun x =>
      ∃ a b e, Trace x a b 1 e ∧ (e:ℝ) ≤ η*log x ∧
        (a:ℝ)+b < (3/log (4/3)-ε)*log x) := by
  let L := benchmark-ε
  by_cases hl : 0 < L
  · obtain ⟨p,hp,hp',hd,hs⟩ := sparse_parameters hl (by unfold L; linarith)
    obtain ⟨t,v,ht,hv,h⟩ := sparse_moment hp'
    obtain ⟨ω,hw,hω⟩ := unlikely_sparse_of_pressure ht hv hd h
    obtain ⟨η,hη,hr⟩ := lower_transfer hl hp hd hs hw hω
    refine ⟨η,hη,hr.mono ?_⟩
    rintro x ⟨a,b,e,q,h1,h2⟩
    exact ⟨a,b,e,q,fun _ => h1,h2⟩
  refine ⟨1,zero_lt_one,rare_empty ?_⟩
  rintro x ⟨a,b,e,_,_,h⟩
  exact h.not_ge ((mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hl)
    (log_nat_nonneg x)).trans (by positivity))

/-- In particular the same lower bound holds for every prescribed
sublinear cap, apart from a power-saving exceptional set. -/
theorem sublinear_cap_lower {E : ℕ → ℝ}
    (hs : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop, E x ≤ η*log x)
    {ε : ℝ} (he : 0 < ε) :
    Rare 1 (fun x => ∃ a b e, Trace x a b 1 e ∧ (e:ℝ) ≤ E x ∧
      (a:ℝ)+b < (3/log (4/3)-ε)*log x) := by
  obtain ⟨η,hη,h⟩ := sparse_lower he
  apply h.mono_eventually (by decide)
  filter_upwards [hs η hη] with x hx
  rintro ⟨a,b,e,q,h1,h2⟩
  exact ⟨a,b,e,q,h1.trans hx,h2⟩

end Bounds.Density
