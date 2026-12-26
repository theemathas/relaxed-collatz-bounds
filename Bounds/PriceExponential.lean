import Bounds.PriceMean
import Bounds.DensityExponential

/-! Exponential upper tails for the optimal cost at any fixed
nonnegative exception price. Use only translations of optimal traces,
whose exception counts are preserved by PriceMeanTrace. -/

noncomputable section
namespace Bounds.Price
open Density RelaxedCollatz Real Finset Filter
open scoped Classical Topology

def moment (t : ℝ) (b : ℕ) (s : ℝ) : ℝ := avg b (fun x => exp (s*A t b x))

theorem moment_zero (t : ℝ) (b : ℕ) : moment t b 0 = 1 := by
  simp [moment,avg_const]

theorem moment_hasDerivAt (t : ℝ) (b : ℕ) : HasDerivAt (moment t b) (mean t b) 0 := by
  have h (i : ℕ) : HasDerivAt (fun s : ℝ => exp (s*A t b i)) (A t b i : ℝ) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (A t b i : ℝ)).exp
  exact (HasDerivAt.fun_sum (u := range (2^b)) (fun i _ => h i)).div_const ((2:ℝ)^b)

theorem moment_test (t : ℝ) (ht : 0 ≤ t) {p : ℝ} (hp : μ t < p) :
    ∃ b : ℕ, 0 < b ∧ ∃ s : ℝ, 0 < s ∧ moment t b s ≤ exp (s*p*b) := by
  obtain ⟨b,hb,h⟩ := μ_test t ht hp
  have h' := (moment_hasDerivAt t b).tendsto_slope_zero_right.eventually (gt_mem_nhds h)
  obtain ⟨s,hs,ha⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and h').exists
  rw [zero_add, moment_zero,smul_eq_mul,inv_mul_lt_iff₀ hs] at ha
  exact ⟨b,hb,s,hs,by linarith only [ha, add_one_le_exp (s*p*b)]⟩

theorem moment_nonneg (t : ℝ) (b : ℕ) (s : ℝ) : 0 ≤ moment t b s := by
  unfold moment avg
  positivity

theorem moment_submul (t : ℝ) (ht : 0 ≤ t) (a b : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    moment t (a+b) s ≤ moment t a s * moment t b s := by
  unfold moment
  rw [avg_split,← avg_mul']
  apply avg_mono
  intro i
  obtain ⟨u,y,e,hi,hcost⟩ := A_run t ht a i
  have h3 : 3^u%2 ≠ 0 := by rw [three_pow_odd]; decide
  have hf (x : ℕ) : exp (s*A t b (x%2^b)) = exp (s*A t b x) := by rw [A_mod t ht]
  rw [← avg_odd (fun x => exp (s*A t b x)) hf y _ h3,← avg_mul]
  apply avg_mono
  intro j
  have h := A_append t ht ((A_stable t ht hi hcost).lift j) b
  rw [←hcost] at h
  rw [← exp_add,exp_le_exp,← mul_add]
  exact mul_le_mul_of_nonneg_left h hs

theorem moment_fill (t : ℝ) (ht : 0 ≤ t) {a : ℕ} {s p : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hp : 0 ≤ p)
    (h : moment t a s ≤ exp (s*p*a)) (b : ℕ) :
    moment t b s ≤ exp (s*p*b+s*a) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hba : b < a
    · apply le_trans _ (avg_const b _).le
      apply avg_mono
      intro x
      rw [exp_le_exp]
      have h' := mul_le_mul_of_nonneg_left
        ((A_bound t ht b x).trans (by exact_mod_cast hba.le : (b:ℝ) ≤ a)) hs.le
      linarith only [h',show 0 ≤ s*p*b by positivity]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hba)
    apply (moment_submul t ht a j hs.le).trans
    apply (mul_le_mul h (ih j (by omega)) (moment_nonneg t _ _) (exp_pos _).le).trans
    rw [← exp_add]
    push_cast
    exact le_of_eq (by ring_nf)

theorem moment_decay (t : ℝ) (ht : 0 ≤ t) {p : ℝ} (hp : μ t < p) :
    ∃ s c : ℝ, 0 < s ∧ 0 < c ∧ ∀ᶠ b : ℕ in atTop,
      moment t b s ≤ exp (s*p*b)*exp (-c*b) := by
  obtain ⟨q,hq,hqp⟩ := exists_between hp
  obtain ⟨a,ha,s,hs,h⟩ := moment_test t ht hq
  let c := s*(p-q)/2
  have hc : 0 < c := by unfold c; have := sub_pos.mpr hqp; positivity
  refine ⟨s,c,hs,hc,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually
    (eventually_ge_atTop (s*a))] with b hb
  apply (moment_fill t ht ha hs ((μ_nonneg t ht).trans hq.le) h b).trans
  rw [← exp_add,exp_le_exp]
  unfold c at hb ⊢
  linarith

theorem over_bound (t : ℝ) (ht : 0 ≤ t) {p : ℝ} (hp : μ t < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b : ℕ in atTop, ∀ M : ℕ,
      mass M (Over t p b) ≤ ((M:ℝ)+2^b)*exp (-c*b) := by
  obtain ⟨s,c,hs,hc,h⟩ := moment_decay t ht hp
  refine ⟨c,hc,h.mono ?_⟩
  intro b hb M
  have hf (x : ℕ) : exp (s*A t b (x%2^b)) = exp (s*A t b x) := by rw [A_mod t ht]
  have hg (g : ℕ) : mass (2^b) (fun i => Over t p b (g+i)) ≤
      (↑(2^b:ℕ):ℝ)*exp (-c*b) := by
    apply le_of_mul_le_mul_right _ (exp_pos (s*p*b))
    apply (mass_tilt (fun i => exp (s*A t b (g+i))) (fun _ => (exp_pos _).le) ?_).trans
    · have hs := sum_odd (fun i => exp (s*A t b i)) hf g 1 (by decide)
      simp only [one_mul] at hs
      rw [hs]
      unfold moment avg at hb
      push_cast
      simpa only [mul_comm, mul_left_comm, mul_assoc] using (div_le_iff₀ (by positivity)).mp hb
    intro i _ hi
    rw [exp_le_exp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_of_lt hi) hs.le
  simpa using mass_complete (N:=M) (by positivity : 0 < 2^b) (exp_pos (-c*b)).le hg

end Bounds.Price
