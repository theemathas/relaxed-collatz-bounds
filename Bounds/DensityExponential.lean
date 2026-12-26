import Bounds.DensityMean
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Concentration above the infimum mean by repeating short blocks. -/

noncomputable section
namespace Bounds.Density
open RelaxedCollatz Real Finset Filter
open scoped Classical Topology

theorem avg_mul (a : ℝ) (b : ℕ) (f : ℕ → ℝ) :
    avg b (fun x => a*f x) = a*avg b f := by
  rw [avg,avg,← mul_sum,mul_div_assoc]

theorem avg_mul' (a : ℝ) (b : ℕ) (f : ℕ → ℝ) :
    avg b (fun x => f x*a) = avg b f*a := by
  rw [avg,avg,← sum_mul,div_mul_eq_mul_div]

theorem avg_odd {b : ℕ} (f : ℕ → ℝ) (hf : ∀ x, f (x%2^b) = f x)
    (g m : ℕ) (hm : m%2 ≠ 0) :
    avg b (fun i => f (g+m*i)) = avg b f := by
  rw [avg,avg,sum_odd f hf g m hm]

def moment (b : ℕ) (t : ℝ) : ℝ := avg b (fun x => exp (t*best b x))

theorem moment_zero (b : ℕ) : moment b 0 = 1 := by
  simp [moment,avg_const]

theorem moment_hasDerivAt (b : ℕ) : HasDerivAt (moment b) (mean b) 0 := by
  have h (i : ℕ) : HasDerivAt (fun t : ℝ => exp (t*best b i)) (best b i : ℝ) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (best b i : ℝ)).exp
  exact (HasDerivAt.fun_sum (u := range (2^b)) (fun i _ => h i)).div_const ((2:ℝ)^b)

theorem moment_test {p : ℝ} (hp : μ < p) :
    ∃ b : ℕ, 0 < b ∧ ∃ t : ℝ, 0 < t ∧ moment b t ≤ exp (t*p*b) := by
  obtain ⟨b,hb,h⟩ := μ_test hp
  have h' := (moment_hasDerivAt b).tendsto_slope_zero_right.eventually (gt_mem_nhds h)
  obtain ⟨t,ht,ha⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and h').exists
  rw [zero_add, moment_zero,smul_eq_mul,inv_mul_lt_iff₀ ht] at ha
  exact ⟨b,hb,t,ht,by linarith only [ha, add_one_le_exp (t*p*b)]⟩

theorem moment_nonneg (b : ℕ) (t : ℝ) : 0 ≤ moment b t := by
  unfold moment avg
  positivity

theorem moment_submul (a b : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    moment (a+b) t ≤ moment a t * moment b t := by
  unfold moment
  rw [avg_split,← avg_mul']
  apply avg_mono
  intro i
  obtain ⟨y,hi⟩ := best_run a i
  have h3 : 3^(best a i)%2 ≠ 0 := by rw [three_pow_odd]; decide
  have hf (x : ℕ) : exp (t*best b (x%2^b)) = exp (t*best b x) := by rw [best_mod]
  rw [← avg_odd (fun x => exp (t*best b x)) hf y _ h3,← avg_mul]
  apply avg_mono
  intro j
  obtain ⟨_,q⟩ := best_run b (y+3^(best a i)*j)
  have h := best_le ((runs_plus hi j).append q)
  rw [← exp_add,exp_le_exp,← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) ht

theorem moment_fill {a : ℕ} {t p : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hp : 0 ≤ p)
    (h : moment a t ≤ exp (t*p*a)) (b : ℕ) :
    moment b t ≤ exp (t*p*b+t*a) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hba : b < a
    · apply le_trans _ (avg_const b _).le
      apply avg_mono
      intro x
      rw [exp_le_exp]
      have h' := mul_le_mul_of_nonneg_left
        (Nat.cast_le (α:=ℝ) |>.mpr ((best_bound b x).trans hba.le)) ht.le
      linarith only [h',show 0 ≤ t*p*b by positivity]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hba)
    apply (moment_submul a j ht.le).trans
    apply (mul_le_mul h (ih j (by omega)) (moment_nonneg _ _) (exp_pos _).le).trans
    rw [← exp_add]
    push_cast
    exact le_of_eq (by ring_nf)

theorem moment_decay {p : ℝ} (hp : μ < p) :
    ∃ t c : ℝ, 0 < t ∧ 0 < c ∧ ∀ᶠ b : ℕ in atTop,
      moment b t ≤ exp (t*p*b)*exp (-c*b) := by
  obtain ⟨q,hq,hqp⟩ := exists_between hp
  obtain ⟨a,ha,t,ht,h⟩ := moment_test hq
  let c := t*(p-q)/2
  have hc : 0 < c := by unfold c; have := sub_pos.mpr hqp; positivity
  refine ⟨t,c,ht,hc,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually
    (eventually_ge_atTop (t*a))] with b hb
  apply (moment_fill ha ht (μ_nonneg.trans hq.le) h b).trans
  rw [← exp_add,exp_le_exp]
  unfold c at hb ⊢
  linarith

def Over (p : ℝ) (b x : ℕ) : Prop := p*b < best b x

theorem over_bound {p : ℝ} (hp : μ < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b : ℕ in atTop, ∀ M : ℕ,
      mass M (Over p b) ≤ ((M:ℝ)+2^b)*exp (-c*b) := by
  obtain ⟨t,c,ht,hc,h⟩ := moment_decay hp
  refine ⟨c,hc,h.mono ?_⟩
  intro b hb M
  have hf (x : ℕ) : exp (t*best b (x%2^b)) = exp (t*best b x) := by rw [best_mod]
  have hg (g : ℕ) : mass (2^b) (fun i => Over p b (g+i)) ≤
      (↑(2^b:ℕ):ℝ)*exp (-c*b) := by
    apply le_of_mul_le_mul_right _ (exp_pos (t*p*b))
    apply (mass_tilt (fun i => exp (t*best b (g+i))) (fun _ => (exp_pos _).le) ?_).trans
    · have hs := sum_odd (fun i => exp (t*best b i)) hf g 1 (by decide)
      simp only [one_mul] at hs
      rw [hs]
      unfold moment avg at hb
      push_cast
      simpa only [mul_comm, mul_left_comm, mul_assoc] using (div_le_iff₀ (by positivity)).mp hb
    intro i _ hi
    rw [exp_le_exp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_of_lt hi) ht.le
  simpa using mass_complete (N:=M) (by positivity : 0 < 2^b) (exp_pos (-c*b)).le hg

end Bounds.Density
