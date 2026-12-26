import Bounds.EntropyPassage
import Bounds.EntropyLimits

/-! One ordinary prefix controls first passage, running cost and the relaxed endgame.
The state cutoff and terminal length bound can diverge arbitrarily slowly. -/
noncomputable section
namespace Bounds.Limits
open Real Density Variable Filter
open scoped Classical

/-- All first-passage clocks at once, using only ordinary iteration. -/
theorem first_passage {f g : ℕ → ℝ} (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop) :
    ZeroDensity (fun x => ¬∀ r : ℝ, f x ≤ r → r ≤ x →
      ∃ t : ℕ, (Prefix.ordinary^[t] x : ℝ) ≤ r ∧
        (∀ k < t, r < (Prefix.ordinary^[k] x : ℝ)) ∧
        |(t:ℝ) - rate*log (x/r)| ≤ g x*√(log x)) := by
  obtain ⟨D,a,K,_,ha,_,h⟩ := passage
  apply transfer ha h
  intro z _
  filter_upwards [hf.eventually (eventually_ge_atTop ((2:ℝ)^z)),
    hg.eventually (eventually_ge_atTop (D*√(z:ℝ)))] with x hs hg' hp r hr hr'
  obtain ⟨t,ht₁,ht₂,ht₃⟩ := hp r (hs.trans hr) hr'
  refine ⟨t,ht₁,ht₂,ht₃.trans ?_⟩
  rw [sqrt_mul (Nat.cast_nonneg _),←mul_assoc]
  exact mul_le_mul_of_nonneg_right hg' (sqrt_nonneg _)

#print axioms first_passage

/-- One path with no exceptions before the last i+j operations. -/
def Route (F G : ℝ) (x : ℕ) : Prop :=
  ∃ a b y i j e : ℕ, Trace x a b y 0 ∧ Trace y i j 1 e ∧
    (y:ℝ) ≤ F ∧ e ≤ i ∧ (↑(i+j:ℕ):ℝ) ≤ min F (√(log x)) ∧
    |(↑(a+b+i+j:ℕ):ℝ) - rate*log x| ≤ G*√(log x) ∧
    (∀ k ≤ a+b, |(k:ℝ)+rate*log (Prefix.ordinary^[k] x)-rate*log x| ≤ G*√(log x)) ∧
    (∀ r : ℝ, F ≤ r → r ≤ x →
      ∃ t ≤ a+b, (Prefix.ordinary^[t] x : ℝ) ≤ r ∧
        (∀ k < t, r < (Prefix.ordinary^[k] x : ℝ)) ∧
        |(t:ℝ) - rate*log (x/r)| ≤ G*√(log x))

private theorem route_of_accurate {C : ℝ} {z : ℕ} (hz : 1 ≤ z)
    {f g : ℕ → ℝ} (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop) :
    ∀ᶠ x : ℕ in atTop, Clock.Accurate C z x → Route (f x) (g x) x := by
  obtain ⟨K,hK⟩ := quadratic_within
  have hl := tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [eventually_gt_atTop 0,hf.eventually (eventually_ge_atTop ((2:ℝ)^z)),
    hf.eventually (eventually_ge_atTop (↑(K*z^2:ℕ):ℝ)),
    hg.eventually (eventually_ge_atTop ((C+rate)*√(z:ℝ)+rate+1)),
    hl.eventually (eventually_ge_atTop (z:ℝ)),
    hl.eventually (eventually_ge_atTop (↑(K*z^2:ℕ):ℝ))]
    with x hx hs hf' hg' hz' hh h
  have hall := passage_of_accurate hz h
  obtain ⟨t,ht,hk⟩ := h
  obtain ⟨a,b,p,rfl⟩ := Resample.ordinary_trace x t
  have hy := p.pos hx
  obtain ⟨i,j,q,hq⟩ := quadratic_finish hK z _ hy (by omega)
  obtain ⟨e,q⟩ := trace_of_runs q
  have hu : (↑(i+j:ℕ):ℝ) ≤ min (f x) (√(log x)) :=
    le_trans (Nat.cast_le.mpr hq) (le_min hf' hh)
  have hy' : (Prefix.ordinary^[a+b] x:ℝ) ≤ f x := le_trans (by exact_mod_cast ht) hs
  have hgp := mul_le_mul_of_nonneg_right hg' (sqrt_nonneg (log x))
  have hr := mul_nonneg rate_pos.le (sqrt_nonneg (log x))
  have hs' := sqrt_nonneg (log x)
  have ht' := mul_nonneg (mul_nonneg rate_pos.le (sqrt_nonneg (z:ℝ))) hs'
  have hα : C*√(z*log x) + (rate+1)*√(log x) ≤ g x * √(log x) := by
    rw [sqrt_mul (Nat.cast_nonneg _)]
    linarith only [hgp,ht']
  refine ⟨a,b,_,i,j,e,p,q,hy',q.exceptions,hu,?_,?_,?_⟩
  · have h₁ : log (Prefix.ordinary^[a+b] x) ≤ √(log x) := by
      have hb := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr hy) (Nat.cast_le.mpr ht)
      push_cast at hb
      rw [log_pow] at hb
      exact hb.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _) Clock.log2_bounds.2).trans hz')
    have h₂ := mul_le_mul_of_nonneg_left h₁ rate_pos.le
    have h₃ := mul_nonneg rate_pos.le (log_nat_nonneg (Prefix.ordinary^[a+b] x))
    have h₄ := (le_min_iff.mp hu).2
    obtain ⟨h₅,h₆⟩ := abs_le.mp (hk (a+b) le_rfl)
    rw [add_assoc (a+b),Nat.cast_add]
    apply abs_le.mpr
    constructor <;> linarith only [hα,h₂,h₃,h₄,h₅,h₆,hr,hs',Nat.cast_nonneg (α:=ℝ) (i+j)]
  · exact fun k hm => (hk k hm).trans (by linarith only [hα,hr,hs'])
  intro r hr₁ hr₂
  obtain ⟨t,ht₁,ht₂,ht₃⟩ := hall r (hs.trans hr₁) hr₂
  refine ⟨t,le_of_not_gt (fun hb => (ht₂ _ hb).not_ge (hy'.trans hr₁)),ht₁,ht₂,ht₃.trans ?_⟩
  rw [sqrt_mul (Nat.cast_nonneg _)]
  linarith only [hgp,hr,hs']

theorem route {f g : ℕ → ℝ} (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop) :
    ZeroDensity (fun x => ¬Route (f x) (g x) x) := by
  obtain ⟨C,a,K,_,ha,_,h⟩ := Clock.uniform
  exact transfer ha h fun _ hz => route_of_accurate hz hf hg

#print axioms route
end Bounds.Limits
