import Bounds.WideClock
import Bounds.ProgressOrdinary

/-! A complementary estimate with an additive inverse-bit-length loss. -/
noncomputable section
namespace Bounds.Wide
open Real Filter Density

variable {C : ℝ}

theorem minor (hc : benchmark < C) :
    ∃ α c L : ℝ, 0<α ∧ 0<c ∧ 0<L ∧
    ∀ᶠ M : ℕ in atTop, ∀ A d z : ℕ, (A:ℝ) ≤ α*M → d ≤ 3^A →
    mass (2^M) (fun x => miss C z (3^A*x+d)) ≤
      (2:ℝ)^M*(L*(exp (-c*z)+1/M)) := by
  obtain ⟨B,U,c,K,hb,_,hC,hK,h⟩ := Progress.strong
  have hp := log_pos (by norm_num : (1:ℝ)<2)
  have hb' : 0<B := by linarith
  let α := log 2/2/B
  let L := 2+K+K/log 2
  refine ⟨α,c,L,by unfold α; positivity,hC,by unfold L; positivity,?_⟩
  have grow := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [grow.eventually (eventually_ge_atTop U),paid hc,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (1/α)),
    eventually_ge_atTop 1] with M hu ht hm hM
  intro A d z hA hd
  have h₀ : 1 ≤ α*M := (div_le_iff₀' (show 0<α by unfold α; positivity)).mp hm
  have h₁ : B*(A+1:ℝ) ≤ log (2^M:ℕ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    apply le_trans (b:=B*(α*M+α*M)) (mul_le_mul_of_nonneg_left (add_le_add hA h₀) hb'.le)
    unfold α
    exact le_of_eq (by field_simp; ring)
  have h₂ := h (2^M) A d z (log M) hu h₁ (by omega)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,exp_neg (log M),exp_log (by positivity)] at h₂
  have hs := small_mass hM
  apply le_trans _ ((mass_or _ _ _).trans (add_le_add hs h₂) |>.trans ?_)
  · apply mass_mono le_rfl
    intro x _ bad
    by_cases hx : M*x < 2^M
    · exact .inl hx
    right
    rintro ⟨t,ht',hy⟩
    obtain ⟨ha,hb⟩ := ambient hM (le_of_not_gt hx) A d
    exact bad ⟨t,ht'.trans (ht _ _ ha hb),hy⟩
  rw [mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have le : K ≤ L := by unfold L; linarith only [show 0 < K/log 2 by positivity]
  have eq : 2/(M:ℝ)+K*((M:ℝ)⁻¹+1/(M*log 2)) = L*(1/M) := by
    unfold L
    field_simp
    ring
  linarith only [eq,mul_le_mul_of_nonneg_right le (exp_pos (-c*z)).le]

end Bounds.Wide
