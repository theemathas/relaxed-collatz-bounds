import Bounds.ProgressionProfile

/-! At a positive density of free bits, polynomially many inputs
have shortest weighted length exceeding the usual coefficient by
the prescribed fraction of 1/log 2 + 1/log 3. -/

noncomputable section
namespace Bounds.Progression
open Density Real Filter

def Scales : Prop := ∀ C : ℕ, ∃ᶠ M : ℕ in atTop, Separate M (C*M)

variable {θ D C r t p η : ℝ} {M B K y h : ℕ}

theorem budget (ht : 0 < θ) (ht' : θ < 1)
    (hB : 2 ≤ B) (hθ : B = width θ M) (hy : y < 2^M)
    (he : C ≤ D+θ*extra-η) (he' : η ≤ θ*extra)
    (hh : D*((h:ℝ)+3) ≤ η*M) (hp : 0 ≤ η) :
    C*log (start B y) ≤ D*(log (start B y) - ((h:ℝ)+3)*log 2)+extra*B*log 2 := by
  have hu := (start_bounds hB hy).2
  have h₁ : θ*((B:ℝ)+M) ≤ B := hθ.symm ▸ width_lower ht ht' M
  have h₂ := mul_le_mul_of_nonneg_right h₁ extra_pos.le
  have h₃ := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr he')
  have h₄ := mul_le_mul_of_nonneg_right he (log_nat_nonneg (start B y))
  have h₅ := log_pos (by norm_num : (1:ℝ)<2)
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right h₂ h₅.le,
    mul_le_mul_of_nonneg_right hh h₅.le,
    mul_nonneg hp (mul_nonneg (Nat.cast_nonneg B) h₅.le)]

theorem fast_bad (s : Setting D r t p) (ht : 0 < θ) (ht' : θ < 1) (hc : 0 < C)
    (hB : 2 ≤ B) (hθ : B = width θ M) (hk : C*((B:ℝ)+M)*log 2 ≤ (K:ℝ)*M)
    (hz : 0 < h) (htime : D*log 2 ≤ (1+p-D*drift p)*h)
    (he : C ≤ D+θ*extra-η) (he' : η ≤ θ*extra)
    (hh : D*((h:ℝ)+3) ≤ η*M) (hp : 0 ≤ η)
    (hy : y < 2^M) (fast : Price.Fast r C (start B y)) :
    Bad t p B h (K*M) y := by
  obtain ⟨a,b,e,q,h⟩ := fast
  obtain ⟨hx,hl⟩ := start_bounds hB hy
  have ha : a+b ≤ K*M := by
    exact_mod_cast (show (a:ℝ)+b ≤ K*M by
      linarith only [h,mul_nonneg s.charge (Nat.cast_nonneg e),hk,
        mul_le_mul_of_nonneg_left hl hc.le])
  by_contra good
  exact h.not_ge ((budget ht ht' hB hθ hy he he' hh hp).trans
    (s.total hz htime hx good q ha))

theorem many (sep : Scales) (hr : 0 ≤ r) (ht : 0 < θ) (ht' : θ < 1)
    (hc : 0 < C) (h : C < Price.speed r+θ*extra) :
    ∃ d : ℝ, 0 < d ∧ ∃ᶠ M : ℕ in atTop,
      mass (2^M) (fun y => Price.Fast r C (start (width θ M) y)) ≤
        (2:ℝ)^M*exp (-d*M) := by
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
  refine ⟨d,hd,?_⟩
  apply ((sep (K+1)).and_eventually (hK.and (hH.and hM))).mono
  intro M hu
  obtain ⟨hs,⟨hB,hk⟩,⟨hz,h₃,h₄⟩,h₅⟩ := hu
  apply le_trans _ (h₅ hs (width θ M))
  exact mass_mono le_rfl (fun _ hy => fast_bad s ht ht' hc hB rfl hk hz h₃ h₁ h₂ h₄ hη.le hy)

theorem slow (sep : Scales) (ht : 0 < θ) (ht' : θ < 1)
    (hc : 0 < C) (h : C < Density.speed+θ*extra) :
    ∃ d : ℝ, 0 < d ∧ ∃ᶠ M : ℕ in atTop,
      mass (2^M) (fun y => (tau (start (width θ M) y):ℝ) < C*log (start (width θ M) y)) ≤
        (2:ℝ)^M*exp (-d*M) := by
  rw [←Price.speed_free] at h
  obtain ⟨d,hd,h'⟩ := many sep le_rfl ht ht' hc h
  refine ⟨d,hd,h'.mono (fun M hm => ?_)⟩
  apply le_trans _ hm
  apply mass_mono le_rfl
  intro y _ q
  have hx : 0 < start (width θ M) y := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,log_zero,mul_zero] at q
    exact q.not_ge (Nat.cast_nonneg _)
  obtain ⟨a,b,p,he⟩ := steps_runs (tau_attained hx)
  obtain ⟨e,r⟩ := trace_of_runs p
  refine ⟨a,b,e,r,?_⟩
  rwa [zero_mul,add_zero,←Nat.cast_add,he]

end Bounds.Progression
