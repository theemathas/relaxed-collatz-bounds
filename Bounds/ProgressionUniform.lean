import Bounds.ProgressionLimit
import Bounds.PriceNet

/-! Uniform lower bounds for a whole frontier on the same inputs. -/
noncomputable section
namespace Bounds.Progression
open Real Finset Filter Density
open scoped Classical

variable {θ C r ε : ℝ} {P Q : ℕ → Prop}

def Thin (θ : ℝ) (P : ℕ → Prop) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∃ K : ℕ, ∀ᶠ M : ℕ in atTop, Separate M (K*M) →
    mass (2^M) (fun y => P (start (width θ M) y)) ≤ (2:ℝ)^M * exp (-d*M)

theorem Thin.finish (h : Thin θ P) :
    ∃ d : ℝ, 0 < d ∧ ∃ᶠ M : ℕ in atTop,
      mass (2^M) (fun y => P (start (width θ M) y)) ≤ (2:ℝ)^M * exp (-d*M) := by
  obtain ⟨d,hd,K,h⟩ := h
  exact ⟨d,hd,((Ridout.separate_often K).and_eventually h).mono fun M p => p.2 p.1⟩

theorem Thin.mono (h : Thin θ P) (hp : ∀ x, Q x → P x) : Thin θ Q := by
  obtain ⟨d,hd,K,h⟩ := h
  refine ⟨d,hd,K,?_⟩
  filter_upwards [h] with M hu hs
  exact (mass_mono le_rfl fun _ _ => hp _).trans (hu hs)

theorem sep_down {M K L : ℕ} (h : Separate M (L*M)) (hi : K ≤ L) :
    Separate M (K*M) := by
  intro a b p q ha hb
  exact h a b p q (ha.trans (Nat.mul_le_mul_right _ hi)) (hb.trans (Nat.mul_le_mul_right _ hi))

theorem Thin.or (h : Thin θ P) (k : Thin θ Q) : Thin θ (fun x => P x ∨ Q x) := by
  obtain ⟨c,hc,K,h⟩ := h
  obtain ⟨d,hd,L,k⟩ := k
  let u := min c d/2
  have hu : 0 < u := by unfold u; positivity
  have h₁ : 2*u ≤ c := by unfold u; linarith only [min_le_left c d]
  have h₂ : 2*u ≤ d := by unfold u; linarith only [min_le_right c d]
  refine ⟨u,hu,max K L,?_⟩
  filter_upwards [h,k, (tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hu)).eventually (eventually_ge_atTop 2)]
    with M hM kM he hs
  change 2 ≤ exp (u*M) at he
  have f (a : ℝ) (ha : 2*u ≤ a) : 2^M*exp (-a*M) ≤ 2^M*exp (-(2*u)*M) :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg ha) (Nat.cast_nonneg _))) (by positivity)
  apply (mass_or _ (fun y => P (start (width θ M) y)) (fun y => Q (start (width θ M) y))).trans
  apply (add_le_add ((hM (sep_down hs (le_max_left ..))).trans (f c h₁))
    ((kM (sep_down hs (le_max_right ..))).trans (f d h₂))).trans
  rw [← show -(2*u)*M + u*M = -u*M by ring,exp_add]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (2:ℝ)^M*exp (-(2*u)*M) by positivity)]

theorem thin_price (hr : 0 ≤ r) (ht : 0 < θ) (ht' : θ < 1)
    (hc : 0 < C) (h : C < Price.speed r+θ*extra) :
    Thin θ (Price.Fast r C) := by
  obtain ⟨D,t,p,s,u,hh⟩ := setting_exists hr h
  let η := min (D+θ*extra-C) (θ*extra)
  have hη : 0 < η := lt_min (sub_pos.mpr hh) (mul_pos ht extra_pos)
  have h₁ : C ≤ D+θ*extra-η := by
    unfold η
    linarith only [min_le_left (D+θ*extra-C) (θ*extra)]
  have h₂ : η ≤ θ*extra := min_le_right _ _
  obtain ⟨K,hK⟩ := eventually_width ht ht' hc
  obtain ⟨L,hL,hH⟩ := s.horizon hη
  obtain ⟨d,hd,hM⟩ := rare s.price s.gain u K hL
  refine ⟨d,hd,K+1,?_⟩
  filter_upwards [hK,hH,hM] with M hB' hH' h₅ hs
  obtain ⟨hB,hk⟩ := hB'
  obtain ⟨hz,h₃,h₄⟩ := hH'
  apply le_trans _ (h₅ hs (width θ M))
  exact mass_mono le_rfl (fun _ hy => fast_bad s ht ht' hc hB rfl hk hz h₃ h₁ h₂ h₄ hη.le hy)

theorem thin_union (S : Finset ℝ) {q : ℝ → ℕ → Prop} (h : ∀ r ∈ S, Thin θ (q r)) :
    Thin θ (fun x => ∃ r ∈ S, q r x) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1,by norm_num,0,Eventually.of_forall fun M _ => ?_⟩
    simp [mass]
    positivity
  | insert a S _ ih =>
    have h₁ := h a (mem_insert_self ..)
    have h₂ := ih (fun r hr => h r (mem_insert_of_mem hr))
    apply (h₁.or h₂).mono
    rintro x ⟨r,hr,hu⟩
    rcases mem_insert.mp hr with rfl|hr
    · exact .inl hu
    exact .inr ⟨r,hr,hu⟩

theorem all_prices (ht : 0 < θ) (ht' : θ < 1) (he : 0 < ε) :
    Thin θ (Price.violation (θ*extra) ε) := by
  let δ := min (ε/2) 1
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨S,hS,h⟩ := Price.finite_test (θ*extra) hd
  have hf (r) (hr : r ∈ S) : Thin θ (Price.Fast r (Price.speed r+θ*extra-δ)) := by
    have h₁ := Price.speed_mono (r:=0) le_rfl (hS r hr)
    rw [Price.speed_free] at h₁
    apply thin_price (hS r hr) ht ht' _ (sub_lt_self _ hd)
    linarith only [h₁,SpeedCanonical.lower_speed,mul_pos ht extra_pos,
      show δ ≤ 1 from min_le_right ..]
  apply (thin_union S hf).mono
  rintro x ⟨a,b,e,t,u⟩
  apply h
  refine ⟨a,b,e,t,lt_of_lt_of_le u ?_⟩
  apply mul_le_mul_of_nonneg_right _ (log_nat_nonneg _)
  linarith only [show δ ≤ ε/2 from min_le_left ..]

/-- The very same inputs work at every cap and every price. -/
theorem frontier (he : 0 < ε) :
    ∃ᶠ x : ℕ in atTop, 2 ≤ x ∧ ∀ a b e, Trace x a b 1 e →
      (Budget.curve (e/log x) + (1/log 2 + 1/log 3) - ε)*log x ≤ (a:ℝ)+b := by
  obtain ⟨θ,ht,ht'⟩ := exists_between (max_lt zero_lt_one
    (show 1-ε/(2*extra) < 1 from sub_lt_self _ (by have := extra_pos; positivity)))
  obtain ⟨ht₁,ht₂⟩ := max_lt_iff.mp ht
  have hθ := (lt_div_iff₀ (mul_pos (by norm_num) extra_pos)).mp
    (show 1-θ < ε/(2*extra) by linarith only [ht₂])
  obtain ⟨d,hd,h⟩ := (all_prices ht₁ ht' (half_pos he)).finish
  apply (transfer (P:=Price.violation (θ*extra) (ε/2)) ht₁ ht' hd h).mono
  intro x hx
  refine ⟨hx.1,fun a b e t => le_trans ?_ (le_of_not_gt
    (fun hh => hx.2 ⟨a,b,e,t,hh⟩))⟩
  apply mul_le_mul_of_nonneg_right _ (log_nat_nonneg _)
  unfold extra at *
  linarith only [hθ]

end Bounds.Progression
