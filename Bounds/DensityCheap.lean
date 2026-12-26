import Bounds.DensityMoment
import Bounds.DensityLower

/-! Count a union over possible crossing times, absorbing the
polynomial factor in the large deviation exponent. -/

noncomputable section
namespace Bounds.Density
open RelaxedCollatz Real Finset Filter
open scoped Classical

theorem unlikely_of_fits {limited : Bool} {p ω c : ℝ} (hc : 0 < c)
    (hfit : ∀ᶠ h : ℕ in atTop, ∀ b : ℕ, b ≤ h → drift p*h ≤ b*log 2 →
      ∀ M : ℕ, mass M (Fits b (p*b) (if limited then ω*h else p*b)) ≤
        ((M:ℝ)+2^h)*exp (-c*h)) :
    Unlikely limited p ω := by
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [hfit,eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually
    (poly_exp 1 (by norm_num : (0:ℝ)<2) (by positivity : 0 < c/2))] with h hf hh hpoly M
  let Q := fun (b x : ℕ) => drift p*h ≤ (b:ℝ)*log 2 ∧
    Fits b (p*b) (if limited then ω*h else p*b) x
  have hQ (b : ℕ) (hb : b < h+1) :
      mass M (Q b) ≤ ((M:ℝ)+2^h)*exp (-c*h) := by
    by_cases hd : drift p*h ≤ b*log 2
    · simpa [Q,hd] using hf b (by omega) hd M
    rw [mass_zero (fun _ _ q => hd q.1)]
    positivity
  apply (mass_bind Q ?_ hQ).trans
  · have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
    rw [pow_one] at hpoly
    have hc' : ((h+1:ℕ):ℝ) ≤ exp (c/2*h) := by push_cast; linarith
    apply (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ ((M:ℝ)+2^h)*exp (-c*h))).trans
    rw [mul_left_comm,← exp_add,show c/2*h+-c*h=-(c/2)*h by ring]
  intro x _ q
  obtain ⟨a,b,y,e,f,ha,hb,hd,he⟩ := q
  refine ⟨b,by omega,hd,a,y,e,f,ha,?_⟩
  split
  · exact he (by assumption)
  exact (Nat.cast_le.mpr f.exceptions).trans ha

theorem unlikely_of_moment {limited : Bool} {p ω c t v : ℝ}
    (ht : 0 < t) (hv : 0 ≤ v) (hc : 0 < c)
    (h : ∀ (b h : ℕ), b ≤ h → drift p*h ≤ b*log 2 →
      t*(p*b)+v*(if limited then ω*h else p*b)+logZ t v*b ≤ -c*h) :
    Unlikely limited p ω := by
  apply unlikely_of_fits hc
  refine .of_forall fun l b hb hd M => ?_
  apply (mass_fits ht hv _ _ _ _).trans
  exact mul_le_mul
    (add_le_add_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hb) _)
    (exp_le_exp.mpr (h b l hb hd)) (exp_pos _).le (by positivity)

/-- No exception cap. Any exponential lower deviation estimate for
the optimal count through exactly b halvings can now be used. -/
theorem unlikely_of_exact {p c : ℝ} (hc : 0 < c) (hd : 0 < drift p)
    (hfit : ∀ᶠ b : ℕ in atTop, ∀ M : ℕ,
      mass M (Fits b (p*b) (p*b)) ≤ ((M:ℝ)+2^b)*exp (-c*b)) :
    Unlikely false p 1 := by
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.mp hfit
  apply unlikely_of_fits (by positivity : 0 < c*drift p/log 2)
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hd).eventually
    (eventually_ge_atTop (b₀*log 2))] with h hh b hb hl M
  have h0 : b₀ ≤ b := Nat.cast_le (α := ℝ) |>.mp
    (le_of_mul_le_mul_right (hh.trans hl) h2)
  apply (hb₀ b h0 M).trans
  refine mul_le_mul (add_le_add_right (pow_le_pow_right₀ (by norm_num) hb) _)
    (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
  field_simp
  linarith only [hl]

theorem unlikely_of_pressure {p t : ℝ} (ht : 0 < t) (hd : 0 < drift p)
    (hp : t*p+logZ t 0 < 0) : Unlikely false p 1 := by
  apply unlikely_of_exact (c := -(t*p+logZ t 0)) (by linarith) hd
  exact .of_forall fun b M => by
    apply (mass_fits ht (le_refl 0) _ _ _ _).trans
    rw [show t*(p*b)+0*(p*b)+logZ t 0*b = -(-(t*p+logZ t 0))*b by ring]

theorem unlikely_sparse_of_pressure {p t v : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hd : 0 < drift p)
    (hp : t*p+logZ t v < 0) :
    ∃ ω : ℝ, 0 < ω ∧ Unlikely true p ω := by
  let c := -(t*p+logZ t v)*drift p/log 2/2
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have hn := neg_pos.mpr hp
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c/v,div_pos hc hv,unlikely_of_moment ht hv.le hc ?_⟩
  intro b h _ hr
  have h1 : v*(c/v) = c := mul_div_cancel₀ _ hv.ne'
  have h3 : 2*c*log 2 = -(t*p+logZ t v)*drift p := by unfold c; field_simp
  have hg : (t*p+logZ t v)*b ≤ -(2*c)*h := by
    apply le_of_mul_le_mul_right _ h2
    linarith only [mul_le_mul_of_nonpos_left hr hp.le,congrArg (· * (h:ℝ)) h3]
  simp only [if_true,← mul_assoc v,h1]
  linarith only [hg]

end Bounds.Density
