import Bounds.HorizonUpper

/-! A local speed law on arbitrary residue classes of moduli supported
on 2 and 3, including moduli larger than the number of observations
by any fixed power. -/
noncomputable section
namespace Bounds.Horizon
open Real Density Prefix Filter

lemma window_bound {R M n : ℕ} {c : ℝ} (hr : 0<R) (hc : 0<c)
    (hh : 1 ≤ window R n) (hl : M ≤ n) :
    exp (-c*window R n) ≤ exp (-(c/√(8*R))*√M) := by
  have h₁ : (M:ℝ) ≤ 8*R*(window R n:ℝ)^2 := by
    exact_mod_cast hl.trans (window_large hr hh)
  have h₂ := Real.sqrt_le_sqrt h₁
  rw [sqrt_mul (by positivity),sqrt_sq (by positivity)] at h₂
  apply exp_le_exp.mpr
  field_simp
  linarith only [h₂]

/-- On each progression the target is
B+a+speed*(M log 2+(G+a) log 3) with a the minimum number
of ups needed to realize B halvings from d. -/
theorem law (K : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop,
      ∀ G B d : ℕ, B+G ≤ K*M → d ≤ 2^B*3^G →
      mass (2^M) (fun y => 2^M ≤ 2*y ∧
        ε*M < |(tau (d+2^B*(3^G*y)):ℝ) - target G B d M|) ≤
        (2:ℝ)^M * exp (-c*√M) := by
  obtain ⟨R,hR,c,hc,h⟩ := lower K he
  obtain ⟨S,hS,w,hw,k⟩ := upper K he
  let a := c/√(8*R)
  let b := w/√(8*S)
  have hr : 0 < R := by omega
  have hs : 0 < S := by omega
  let u := min a b/2
  have hu : 0 < u := by unfold u a b; positivity
  refine ⟨u,hu,?_⟩
  filter_upwards [h,k,(tendsto_exp_atTop.comp (root_grow.const_mul_atTop hu)).eventually
    (eventually_ge_atTop 3),(window_grow hr).eventually (eventually_ge_atTop 1),
    (tendsto_add_atTop_nat 1).eventually
      ((window_grow hs).eventually (eventually_ge_atTop 1))] with M hm km h₀ h₁ h₂
  intro G B d hB hd
  change 3 ≤ exp (u*√M) at h₀
  have hlo := hm G B d hB hd
  have hhi := km G B d hB hd
  have both := add_le_add hlo hhi
  apply le_trans _ ((mass_or (2^M) _ _).trans both |>.trans ?_)
  · apply mass_mono le_rfl
    intro y _ hx
    apply and_or_left.mp
    refine ⟨hx.1,?_⟩
    rcases lt_abs.mp hx.2 with hl|hl
    · exact Or.inr (by linarith only [hl])
    exact Or.inl (by linarith only [hl])
  have h₃ := add_le_add
    (mul_le_mul_of_nonneg_left (window_bound hr hc h₁ (le_refl M)) (by positivity : 0 ≤ (2:ℝ)^M))
    (mul_le_mul_of_nonneg_left (window_bound hs hw h₂ (Nat.le_succ M)) (by positivity : 0 ≤ (2:ℝ)^(M+1)))
  apply h₃.trans
  rw [pow_succ,mul_right_comm ((2:ℝ)^M)]
  let F := fun x : ℝ => (2:ℝ)^M*exp (-x*√M)
  have ha (x : ℝ) (hx : 2*u ≤ x) : F x ≤ F (2*u) :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hx) (sqrt_nonneg _))) (by positivity)
  have hv : F u = F (2*u)*exp (u*√M) := by
    unfold F
    rw [mul_assoc,←exp_add]
    ring_nf
  change F a + F b * 2 ≤ F u
  rw [hv]
  have hab : 2*u = min a b := by unfold u; ring
  linarith only [ha a (hab.trans_le (min_le_left ..)),ha b (hab.trans_le (min_le_right ..)),
    mul_le_mul_of_nonneg_left h₀ (show 0 ≤ F (2*u) by unfold F; positivity)]

end Bounds.Horizon
