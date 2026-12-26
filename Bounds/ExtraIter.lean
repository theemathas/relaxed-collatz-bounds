import Bounds.ExtraBand
import Bounds.PulsePower

/-! Iterate the gain on successively larger ranges of precision.
The unused precision E can be a fixed fraction of the total,
depending on the power of decay requested. -/
noncomputable section
namespace Bounds.Tao
open Filter

theorem pulse_layers {B : ℕ} (hb : 0 < B)
    (hp : ∀ᶠ q : ℕ in atTop, PulseBound q (q^B)) (n : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ s E, E ≤ s → q^(B+1) ≤ s →
      ∀ F, Loose E F → Band F (50^n*s) (targetMass q n) := by
  induction n with
  | zero =>
    refine Eventually.of_forall (fun q s E _ _ F h r _ k _ => ?_)
    simpa [targetMass] using (h.range r k).2
  | succ n ih =>
    obtain ⟨L,hL⟩ := eventually_atTop.1 (levy_small (n+1) (by norm_num : (0:ℝ)<1))
    filter_upwards [eventually_ge_atTop L, eventually_ge_atTop 1, ih,hp,cash]
      with q hl hq hi ht he s E hs hx F h
    have h₁ : q ≤ q^B := Nat.le_self_pow hb.ne' _
    have h₂ : s ≤ 50^n*s := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ',mul_assoc]
    rw [pow_succ'] at hx
    apply band h (hs.trans h₂) hq h₁ (hx.trans h₂) (hi s E hs (by rwa [pow_succ']) F h) ht _ he
    exact fun d hd => hL d (hl.trans (h₁.trans hd))

theorem choose_grid {M r B L : ℕ} (hm : 0<M) (hb : 0<B) (hr : M*L^B ≤ r) :
    ∃ q : ℕ, L ≤ q ∧ M*q^B ≤ r ∧ r < M*(q+1)^B := by
  have he : ∃ q : ℕ, r < M*(q+1)^B := by
    refine ⟨r,lt_of_lt_of_le (Nat.lt_succ_self r) ?_⟩
    exact (Nat.le_self_pow hb.ne' _).trans (Nat.le_mul_of_pos_left _ hm)
  let q := Nat.find he
  have hq : r < M*(q+1)^B := Nat.find_spec he
  have hl : L ≤ q := by
    by_contra! h
    exact hq.not_ge (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h B)) hr)
  refine ⟨q,hl,?_,hq⟩
  rcases Nat.eq_zero_or_pos q with h|h
  · have : L = q := by omega
    rwa [←this]
  simpa only [Nat.sub_add_cancel h] using le_of_not_gt (Nat.find_min he
    (show q-1 < q by omega))

theorem decay : Decay := by
  intro A
  obtain ⟨B,hb,hp⟩ := Pulses.power
  let n := (B+1)*A
  let M := 50^n
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((pulse_layers hb hp n).and (eventually_ge_atTop 1))
  refine ⟨M,hm, (M*L^(B+1)+1:ℝ)^A+((M:ℝ)*4^(B+1))^A,
    by positivity,fun E r F h he k hk => ?_⟩
  by_cases hr : M*L^(B+1) ≤ r
  · obtain ⟨q,hq,h₁,h₂⟩ := choose_grid hm (by omega : 0<B+1) hr
    obtain ⟨hu,hp'⟩ := hL q hq
    have hv := hu (max E (q^(B+1))) E (le_max_left ..) (le_max_right ..) F h
      r (by change M*_ ≤ r; rw [max_def]; split <;> assumption) k hk
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (r+1:ℝ)^A)).trans
    have hh : (r+1:ℝ) ≤ M*(2*(q:ℝ))^(B+1) := by
      exact_mod_cast (show r+1 ≤ M*(2*q)^(B+1) from le_trans h₂
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : q+1 ≤ 2*q) _)))
    have hq' : (0:ℝ)<q := by exact_mod_cast hp'
    rw [targetMass,show n=(B+1)*A from rfl,pow_mul (2/(q:ℝ)),←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (2/(q:ℝ))^(B+1)))
    rw [mul_assoc,←mul_pow,show 2*(q:ℝ)*(2/q)=4 by field_simp;ring]
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    apply le_trans (mul_le_of_le_one_right (by positivity) (h.range ..).2)
    exact pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (show r+1 ≤ M*L^(B+1)+1 by omega)) _

#print axioms decay
end Bounds.Tao
