import Bounds.LadderVariableAllocate
import Bounds.LadderVariableLoss

/-! For every sufficiently large sublinear budget the ordinary
benchmark admits a square-root improvement outside an exponentially
small exceptional set in the square root of the budget. -/

noncomputable section
namespace Bounds.Variable
open Real Density Finset
open scoped Classical

variable {E L M A d S : ℝ} {N m u T : ℕ}

private theorem mass_complete (fin : Terminal A) (ha : 1 ≤ A)
    (hN : 0 < N) (hl : L = log N) (hL : 1 ≤ L) (hm : 1 ≤ M) (hm' : M ≤ L)
    (hs : 0 ≤ S) (hroom : 1000*(1+log L) ≤ M)
    (hb : 200 ≤ ((340*m^2*u:ℕ):ℝ)) (hb' : 4*((340*m^2*u:ℕ):ℝ) ≤ L)
    (he : (u:ℝ)+A*M^2 ≤ E)
    (had : 30+100000*√(M*L)+A*M^2+S ≤ (m:ℝ)*u/8)
    (hf : mass N (fun x => ¬ Front m u x) ≤ 2*N*exp (-M/4)) :
    mass N (fun x => ¬ Success E S x) ≤ 8*N*exp (-M/4) := by
  let T := ⌈30*L⌉₊
  have h₁ : 30*L ≤ T := Nat.le_ceil _
  have h₂ : (T:ℝ) ≤ 30*L+1 := (Nat.ceil_lt_add_one
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 30) (zero_le_one.trans hL))).le
  obtain ⟨ht,hd⟩ := transfer_room hL h₂ hroom
  let B := fun x => Early L x ∨ (¬ Front m u x) ∨ Dangerous M T x
  apply (mass_mono (Q:=B) le_rfl ?_).trans
  · have he' : mass N (Early L) ≤ 2*N*exp (-M/4) := by
      apply (early_mass hN hl hm').trans
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hm])) (by positivity)
    exact (mass_or ..).trans ((add_le_add he' ((mass_or ..).trans
      (add_le_add hf (danger_small hd hm N)))).trans (le_of_eq (by ring)))
  intro x hx h
  by_cases h₃ : Early L x
  · exact .inl h₃
  have hx' := not_not.mp h₃
  have h₄ : log x ≤ L := by
    rw [hl]
    exact log_le_log (Nat.cast_pos.mpr hx'.1) (Nat.cast_le.mpr hx.le)
  by_cases h₅ : Front m u x
  · exact .inr (.inr (Classical.byContradiction fun hg =>
      h (complete fin ha hm hs (zero_le_one.trans hL) h₁ ht hb hb'
        he had hx'.1 hx'.2 h₄ h₅ hg)))
  exact .inr (.inl h₅)

private theorem calibration (ha : 1 ≤ A) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ 10^33*A*c ≤ 1 ∧ 10^10*c ≤ d := by
  have hp : 0 < A := zero_lt_one.trans_le ha
  obtain ⟨c,hc,hh⟩ := exists_between (show 0 < min (1/(10^33*A)) (d/10^10) by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hh
  exact ⟨c,hc,by linarith only [(lt_div_iff₀ (by positivity)).mp h₁],
    by linarith only [(lt_div_iff₀ (by norm_num)).mp h₂]⟩

theorem mass_upper :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (E : ℝ), 1 ≤ E → E ≤ log N →
      1+log (log N) ≤ c*√E →
      mass N (fun x => ¬ Success E (√(E*log N)/100000000) x) ≤
        8*N*exp (-(250*c)*√E) := by
  obtain ⟨A,ha,fin⟩ := terminal
  obtain ⟨d,hd,hd',h⟩ := front_mass
  obtain ⟨c,hc,hc₁,hc₂⟩ := calibration ha hd
  refine ⟨c,hc,?_⟩
  intro N E hE hL hroom
  have hN : 0 < N := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,log_zero] at hL
    linarith
  have hl := hE.trans hL
  have hq := sqrt_nonneg E
  have hle : √E ≤ E := by
    nlinarith only [sq_sqrt (zero_le_one.trans hE),
      mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr hE) hq]
  let M := 1000*c*√E
  have h₁ : 1000*(1+log (log N)) ≤ M := by unfold M; linarith only [hroom]
  have h₂ : 1 ≤ M := by linarith only [h₁,log_nonneg hl]
  have h₃ : 10^30*A*M ≤ √E := by
    unfold M
    linarith only [mul_le_mul_of_nonneg_right hc₁ hq]
  obtain ⟨hE',hcap,hs⟩ := afford hE hL ha h₂ h₃
  obtain ⟨m,u,hm,hu,hu',hb,hb',ha'⟩ := choose_front hE' hL

  have h₄ : M ≤ d*u/2 := by
    unfold M
    linarith only [mul_le_mul_of_nonneg_right hc₂ hq,
      mul_le_mul_of_nonneg_left (hle.trans hu) hd.le,mul_nonneg hd.le (Nat.cast_nonneg u)]
  have h₅ : M ≤ log N := by
    linarith only [h₄,hL,hu',hE,mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg u)]
  rw [show -(250*c)*√E = -M/4 by unfold M; ring]
  exact mass_complete fin ha hN rfl hl h₂ h₅ (by positivity) h₁ hb hb'
    (by linarith only [hu',hcap,hE]) (by linarith only [hs,ha'])
    ((h m u N hm).trans (front_small hN rfl hb' h₄))

#print axioms mass_upper
end Bounds.Variable
