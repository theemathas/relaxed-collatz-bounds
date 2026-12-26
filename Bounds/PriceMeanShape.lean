import Bounds.PriceMeanPattern
import Bounds.PriceExponential
import Bounds.DensitySparse

/-! Concavity in the price follows by taking infima of affine costs.
The limiting price at infinity is the ordinary up rate, proved via
the two-parameter entropy bound. Combined with the strict finite-price
gap this forces strict increase everywhere on the nonnegative ray. -/

noncomputable section
namespace Bounds.Price
open Density Real Finset Filter
open scoped Classical Topology

theorem avg_linear (b : ℕ) (v w : ℝ) (f g : ℕ → ℝ) :
    avg b (fun x => v*f x + w*g x) = v*avg b f + w*avg b g := by
  simp only [avg,sum_add_distrib,←mul_sum,add_div,mul_div_assoc]

theorem μ_concave (t : ℝ) (ht : 0 ≤ t) (u : ℝ) (hu : 0 ≤ u)
    {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : v+w=1) :
    v*μ t+w*μ u ≤ μ (v*t+w*u) := by
  have htu : 0 ≤ v*t+w*u := by positivity
  apply le_μ _ htu
  intro b _
  have h (x : ℕ) : v*A t b x + w*A u b x ≤ A (v*t+w*u) b x := by
    obtain ⟨a,y,e,p,h⟩ := A_run _ htu b x
    linarith only [h,mul_le_mul_of_nonneg_left (A_le t ht p) hv,
      mul_le_mul_of_nonneg_left (A_le u hu p) hw,congrArg (· * (a:ℝ)) hs]
  have ha := avg_mono b h
  rw [avg_linear] at ha
  change v*mean t b+w*mean u b ≤ mean (v*t+w*u) b at ha
  linarith only [ha,mul_le_mul_of_nonneg_left (μ_mean t ht b) hv,
    mul_le_mul_of_nonneg_left (μ_mean u hu b) hw]

theorem price_floor {t p δ : ℝ} (ht : 0 < t) (hd : p ≤ t*δ)
    {s v : ℝ} (hs : 0 < s) (hv : 0 ≤ v) (hp : s*p+v*δ+logZ s v < 0) :
    p ≤ μ t := by
  by_contra! hlt
  obtain ⟨c,hc,h⟩ := over_bound t ht.le hlt
  let d := -(s*p+v*δ+logZ s v)
  have hsmall (r : ℝ) (hr : 0 < r) : ∀ᶠ b : ℕ in atTop, exp (-r*b) < 1/4 := by
    have h' := tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
    simpa [neg_mul,Function.comp_def] using
      h'.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num))
  obtain ⟨b,hb,hc',hd'⟩ := (h.and ((hsmall c hc).and (hsmall d (neg_pos.mpr hp)))).exists
  have hsum : (2:ℝ)^b ≤ mass (2^b) (Over t p b) + mass (2^b) (Fits b (p*b) (δ*b)) := by
    let P := fun x => Over t p b x ∨ Fits b (p*b) (δ*b) x
    have hP (x : ℕ) : P x := by
      by_cases ho : Over t p b x
      · exact .inl ho
      have ha : A t b x ≤ p*b := le_of_not_gt ho
      obtain ⟨a,y,e,w,he⟩ := A_run t ht.le b x
      refine .inr ⟨a,y,e,w,?_,?_⟩
      · linarith only [ha,he,show 0 ≤ t*e by positivity]
      apply le_of_mul_le_mul_left _ ht
      linarith only [ha,he,Nat.cast_nonneg (α:=ℝ) a,
        mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg b)]
    have hfull : mass (2^b) P = (2:ℝ)^b := by simp [mass_eq,hP]
    exact hfull.symm.le.trans (mass_or _ _ _)
  have hfit := mass_fits hs hv b (2^b) (p*b) (δ*b)
  rw [show s*(p*b)+v*(δ*b)+logZ s v*b = -d*b by unfold d; ring] at hfit
  have hover := hb (2^b)
  push_cast at hfit hover
  linarith only [hsum,hfit,hover,mul_lt_mul_of_pos_left hc' (by positivity : 0 < (2:ℝ)^b),
    mul_lt_mul_of_pos_left hd' (by positivity : 0 < (2:ℝ)^b)]

theorem μ_large {p : ℝ} (hp : p < 1/2) : ∀ᶠ t : ℝ in atTop, p ≤ μ t := by
  obtain ⟨s,v,hs,hv,h⟩ := sparse_moment hp
  let δ := -(s*p+logZ s v)/(2*v)
  have hd : 0 < δ := div_pos (neg_pos.mpr h) (by positivity)
  have hδ : s*p+v*δ+logZ s v < 0 := by
    have he : v*δ = -(s*p+logZ s v)/2 := by unfold δ; field_simp
    linarith only [he,h]
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (p/δ)] with t ht ht'
  exact price_floor ht ((div_le_iff₀ hd).mp ht') hs hv.le hδ

theorem μ_limit : Tendsto μ atTop (𝓝 (1/2)) := by
  apply tendsto_order.mpr
  constructor
  · intro p hp
    obtain ⟨q,hq,hq'⟩ := exists_between hp
    exact (μ_large hq').mono fun _ h => hq.trans_le h
  intro p hp
  exact (eventually_ge_atTop 0).mono fun t ht => (μ_half t ht).trans_lt hp

theorem μ_strict (t : ℝ) (ht : 0 ≤ t) (u : ℝ) (h : t < u) : μ t < μ u := by
  obtain ⟨v,hv,hv'⟩ := ((eventually_gt_atTop u).and
    (μ_limit.eventually (lt_mem_nhds (μ_lt_half t ht)))).exists
  have hp : 0 < v-t := sub_pos.mpr (h.trans hv)
  have hs : (v-u)/(v-t)+(u-t)/(v-t) = 1 := by field_simp; ring
  have he : (v-u)/(v-t)*t+(u-t)/(v-t)*v = u := by field_simp; ring
  have hw : 0 < (u-t)/(v-t) := div_pos (sub_pos.mpr h) hp
  have ha := μ_concave t ht v (by linarith) (div_pos (sub_pos.mpr hv) hp).le hw.le hs
  rw [he] at ha
  linarith only [ha,mul_lt_mul_of_pos_left hv' hw,congrArg (· * μ t) hs]

end Bounds.Price
