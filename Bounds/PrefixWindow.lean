import Bounds.PrefixTest
import Bounds.ProgressionProfile

/-! A typical post-prefix observation can use a window up to M/20.
At a square-root window even the final quadratic cost is affordable. -/
noncomputable section
namespace Bounds.Prefix
open Real Density Progression Filter

variable {M h R K d A B : ℕ} {c : ℝ}

def window (R M : ℕ) := Nat.sqrt (M/R)

theorem window_grow (hR : 0 < R) : Tendsto (window R) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [(grow hR).eventually (eventually_ge_atTop (k*k))] with M h
  exact Nat.le_sqrt.mpr h

theorem window_small (R M : ℕ) : window R M ^ 2 * R ≤ M := by
  have h : window R M * window R M ≤ M / R := Nat.le_sqrt.mp le_rfl
  rw [sq]
  exact (Nat.mul_le_mul_right _ h).trans (by rw [mul_comm]; exact Nat.mul_div_le M R)

theorem window_large (hR : 0 < R) (hh : 1 ≤ window R M) :
    M ≤ 8*R*window R M ^ 2 := by
  have h₁ : M/R < (window R M+1)^2 := Nat.lt_succ_sqrt' _
  have h₂ := Nat.pow_le_pow_left (show window R M+1 ≤ 2*window R M by omega) 2
  calc
    _ ≤ M/R*R+R := (Nat.lt_mul_div_succ M hR).le.trans_eq (by ring)
    _ ≤ (window R M+1)^2*R := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ h₁
    _ ≤ (2*window R M)^2*R := Nat.mul_le_mul_right _ h₂
    _ ≤ _ := by
      rw [show (2*window R M)^2*R = 4*R*window R M^2 by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem buffer (K : ℕ) (hR : 20 ≤ R) (hc : 0 < c) :
    ∀ᶠ M : ℕ in atTop, K*M ≤ 2^(window R M) ∧
      40*((↑(K*M:ℕ):ℝ)+1)^3 ≤ exp (c/2*window R M) := by
  let C := 8*(K:ℝ)*R+1
  have hp : 0 < C := by unfold C; positivity
  have hu := window_grow (by omega : 0 < R)
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp hu
  filter_upwards [hu.eventually (eventually_ge_atTop 1),
    ht.eventually (poly_exp 2 hp (log_pos (by norm_num : (1:ℝ)<2))),
    ht.eventually (poly_exp 6 (by positivity : 0 < 40*C^3) (half_pos hc))] with M hm h₂ h₃
  let t : ℝ := window R M
  change C*t^2 ≤ exp (log 2*(window R M:ℝ)) at h₂
  change 40*C^3*t^6 ≤ exp (c/2*(window R M:ℝ)) at h₃
  have ht₁ : 1 ≤ t^2 := one_le_pow₀ (by unfold t; exact_mod_cast hm)
  have ht₂ : (M:ℝ) ≤ 8*R*t^2 := by
    unfold t; exact_mod_cast window_large (by omega : 0<R) hm
  have hk : (K:ℝ)*M+1 ≤ C*t^2 := by
    unfold C
    linarith only [ht₁,mul_le_mul_of_nonneg_left ht₂ (Nat.cast_nonneg (α:=ℝ) K)]
  rw [mul_comm (log 2),exp_nat_mul,exp_log (by norm_num)] at h₂
  constructor
  · exact_mod_cast (show (K:ℝ)*M ≤ 2^(window R M) by linarith only [hk,h₂])
  push_cast
  apply le_trans _ h₃
  rw [show 40*C^3*t^6 = 40*(C*t^2)^3 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk _) (by norm_num)

def Tail (P : ℕ → ℕ → Prop) :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℕ in atTop, ∀ U : ℕ,
    mass U (P h) ≤ ((U:ℝ)+2^h)*exp (-c*h)

theorem tail {P : ℕ → ℕ → Prop} (hp : Tail P)
    (hm : ∀ h z, P h z → P h (z%2^h)) (K : ℕ) (hR : 20 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop, K*M ≤ 2^(window R M) ∧
    ∀ A B d : ℕ, A ≤ K*M → d ≤ 2^B*3^A →
      mass (2^M) (Bad (P (window R M)) A B d (window R M) (K*M)) ≤
      (2:ℝ)^M * exp (-c*window R M) := by
  obtain ⟨c,hc,h⟩ := hp
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [eventually_ge_atTop 100,Roth.separate (K+K+1),
    (window_grow (by omega : 0 < R)).eventually h,
    buffer K hR hc] with M hn hs hh hb
  refine ⟨hb.1,fun A B d ha hd => ?_⟩
  have hw : window R M ≤ M/20 := (Nat.sqrt_le_self _).trans
    (Nat.div_le_div_left hR (by decide))
  have hr : K*M+window R M+A ≤ (K+K+1)*M := by rw [Nat.succ_mul,add_mul]; omega
  have hh' := hh (2^(window R M))
  rw [Nat.cast_pow,Nat.cast_ofNat] at hh'
  exact rare_at hs hn hr hw (hm _) hb.1 hh' hb.2 hd

end Bounds.Prefix
