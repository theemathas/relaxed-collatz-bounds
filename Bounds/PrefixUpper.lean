import Bounds.PrefixWindow

/-! Upper tail for the optimal time along any sufficiently long
translated progression with step a power of three. -/
noncomputable section
namespace Bounds.Prefix
open Real Filter Density
open scoped Classical

variable {M A d y R : ℕ} {C ε : ℝ}

def odd (A d y : ℕ) := d+3^A*y

theorem odd_height (hd : 0 < d) (hu : d ≤ 3^A) (hy : y < 2^M) :
    log (odd A d y) ≤ A*log 3+M*log 2 := by
  have hx : 0 < odd A d y := by unfold odd; positivity
  have hv : odd A d y ≤ 3^A*2^M := by
    apply le_trans (Nat.add_le_add_right hu _)
    rw [add_comm,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hy
  have h := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr hx) (Nat.cast_le.mpr hv)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
    log_mul (by positivity) (by positivity),log_pow,log_pow] at h
  exact h

def Failure (C ε : ℝ) (A d M y : ℕ) :=
  C*log (odd A d y)+ε*M < tau (odd A d y)

theorem upper (K : ℕ) (hc : speed < C) (he : 0 < ε) :
    ∃ R : ℕ, 20 ≤ R ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop,
    ∀ A d : ℕ, A ≤ K*M → 0 < d → d ≤ 3^A →
      mass (2^M) (Failure C ε A d M) ≤ (2:ℝ)^M * exp (-c*window R M) := by
  obtain ⟨p,hp,hc'⟩ := speed_test hc
  obtain ⟨S,hS⟩ := quadratic_within
  have hC := speed_pos.trans hc
  obtain ⟨R,hR⟩ := exists_nat_gt (max 20 (S/ε))
  obtain ⟨hr,hr'⟩ := max_lt_iff.mp hR
  have hR' : 20 ≤ R := by exact_mod_cast hr.le
  obtain ⟨J,hJ⟩ := exists_nat_gt (max (K:ℝ) (C*(K*log 3+log 2)))
  obtain ⟨hj,hj'⟩ := max_lt_iff.mp hJ
  have hk : K ≤ J := by exact_mod_cast hj.le
  have hm : ∀ h z, Over p h z → Over p h (z%2^h) := by
    intro h z
    unfold Over
    rw [best_mod]
    exact id
  obtain ⟨c,hc₀,h⟩ := tail (over_bound hp) hm J hR'
  refine ⟨R,hR',c,hc₀,?_⟩
  filter_upwards [h,((tendsto_natCast_atTop_atTop (R:=ℝ)).comp
    (window_grow (by omega : 0<R))).eventually (eventually_ge_atTop (C*log 2))] with M hM hm'
  intro A d ha hd hu
  have ha' := ha.trans (Nat.mul_le_mul_right M hk)
  apply le_trans _ (hM.2 A 0 d ha' (by simpa using hu))
  apply mass_mono le_rfl
  intro y hy hf
  by_contra hn
  have hs : ¬ Hit (Over p (window R M)) (J*M) (2^(window R M)) (odd A d y) := by
    rintro ⟨a,b,z,e,q,h₁,h₂,h₃⟩
    exact hn ⟨a,b,z,e,by simpa [input,odd] using q,Nat.zero_le _,h₁,h₂,h₃⟩
  have ht : ⌊C*log (odd A d y)⌋₊ ≤ J*M := by
    apply Nat.floor_le_of_le
    have h₃ : 0 ≤ log 3 := log_nonneg (by norm_num)
    have h₀ : (A:ℝ) ≤ K*M := by exact_mod_cast ha
    have h₁ := mul_le_mul_of_nonneg_right h₀ h₃
    have h₂ := odd_height hd hu hy
    push_cast
    linarith only [mul_le_mul_of_nonneg_left h₁ hC.le,mul_le_mul_of_nonneg_left h₂ hC.le,
      mul_le_mul_of_nonneg_right hj'.le (Nat.cast_nonneg M)]
  have hx : 0 < odd A d y := by unfold odd; positivity
  have h₄ := (twoPart_of_not_hit hC.le (mean_block hC hc' hm')
    (quadratic_finish hS _) hx ht hM.1 hs).cost hx
  have h₀ := (div_lt_iff₀' he).mp hr'
  have h₁ : (window R M:ℝ)^2*R ≤ M := by exact_mod_cast window_small R M
  push_cast at h₄
  unfold Failure at hf
  linarith only [hf,h₄,mul_le_mul_of_nonneg_left h₁ he.le,
    mul_le_mul_of_nonneg_right h₀.le (sq_nonneg (window R M:ℝ))]

end Bounds.Prefix
