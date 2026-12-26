import Bounds.LadderTaoResidue

/-!
# A majorant for paired binary digits

Trit count drops by the number of ones in the pair. Each pair divides
the frequency by four modulo the current power of three. The mixed pair
gets a discount unless its new phase is very close to an integer.
-/

noncomputable section
namespace Bounds.Tao
open scoped Classical

def Muted (r : ℕ) (k : ℤ) : Prop :=
  ∃ z, 4*z ≡ k [ZMOD 3^r] ∧ 32 * |z| ≤ 3^r

def charge (r : ℕ) (k : ℤ) := if Muted r k then (1:ℝ) else atten

structure Envelope (F : ℕ → ℤ → ℝ) : Prop where
  range : ∀ r k, 0 ≤ F r k ∧ F r k ≤ 1
  base : ∀ r ≤ 1, ∀ k, F r k = 1
  periodic : ∀ {r k l}, k ≡ l [ZMOD 3^r] → F r k = F r l
  step : ∀ {r k a}, 2 ≤ r → 4*a ≡ k [ZMOD 3^r] →
    F r k ≤ (F r a + 2*charge r k*F (r-1) a + F (r-2) a)/4

variable {r d s j z i : ℕ} {u k a : ℤ} {F : ℕ → ℤ → ℝ}

theorem charge_bound (r : ℕ) (k : ℤ) : 0 ≤ charge r k ∧ charge r k ≤ 1 := by
  unfold charge
  split <;> norm_num [atten]

theorem quarter (r : ℕ) (k : ℤ) : ∃ a, 4*a ≡ k [ZMOD 3^r] := by
  obtain ⟨v,hv⟩ := Int.mod_coprime
    ((show Nat.Coprime 4 3 by decide).pow_right r)
  refine ⟨v*k,?_⟩
  simpa [mul_assoc] using hv.mul_right k

theorem primitive (h : 0 < r) (hk : ¬ 3 ∣ k) (ha : 4*a ≡ k [ZMOD 3^r]) :
    ¬ 3 ∣ a := by
  have h₁ := ha.of_dvd (dvd_pow_self (3:ℤ) h.ne')
  exact fun he => hk (h₁.dvd_iff.mp (dvd_mul_of_dvd_right he _))

theorem Envelope.plain (h : Envelope F) (r : ℕ) (a : ℤ) :
    F r (4*a) ≤ (F r a + 2*F (r-1) a + F (r-2) a)/4 := by
  by_cases hr : 2 ≤ r
  · apply (h.step hr (Int.ModEq.refl _)).trans
    linarith only [mul_le_mul_of_nonneg_right (charge_bound r (4*a)).2 (h.range (r-1) a).1]
  rw [h.base _ (by omega),h.base _ (by omega),h.base _ (by omega),h.base _ (by omega)]
  norm_num

theorem Envelope.unroll (h : Envelope F) (r d : ℕ) (u : ℤ) :
    F r (4^d*u) ≤ mix (2*d) (fun i => F (r-i) u) 0 := by
  induction d generalizing r with
  | zero => simp [mix]
  | succ d ih =>
    have shift (p : ℕ) : F (r-p) (4^d*u) ≤ mix (2*d) (fun i => F (r-i) u) p := by
      have hh := mix_shift (2*d) (fun i => F (r-i) u) p 0
      simp only [Nat.zero_add] at hh
      rw [←hh]
      simpa only [Nat.sub_sub,Nat.add_comm p] using ih (r-p)
    rw [pow_succ',mul_assoc,mix_pair]
    apply (h.plain r _).trans
    simp only [Nat.zero_add]
    have h₀ := shift 0
    rw [Nat.sub_zero] at h₀
    linarith only [h₀,shift 1,shift 2]

theorem quiet_of_muted (hj : 2 ≤ j) (hr : s+(i+z)=r)
    (hk : 4^j*k ≡ u [ZMOD 3^s]) (hu : |u| ≤ 3^s)
    (hm : Muted s k) : Quiet u r j z i := by
  obtain ⟨a,ha,hb⟩ := hm
  have hc : 4^(j+1)*a ≡ u [ZMOD 3^s] := by
    rw [pow_succ,mul_assoc]
    exact (ha.mul_left _).trans hk
  obtain ⟨q,hq⟩ := Int.modEq_iff_add_fac.mp hc
  refine ⟨q,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (by positivity : (0:ℤ) < 3^s)
    have h₁ : (3:ℤ)^s*|q| ≤ |u|+4^(j+1)*|a| := by
      rw [←abs_of_pos (show (0:ℤ) < 3^s by positivity),←abs_mul,
        show (3:ℤ)^s*q=u-4^(j+1)*a by linarith only [hq]]
      simpa only [abs_mul,abs_of_pos (show (0:ℤ) < 4^(j+1) by positivity)] using
        abs_sub u ((4:ℤ)^(j+1)*a)
    have h₂ : (32:ℤ) ≤ 4^(j+1) := by
      exact le_trans (by decide : (32:ℤ) ≤ 4^3)
        (pow_le_pow_right₀ (by decide) (by omega))
    linarith only [h₁,hu,mul_le_mul_of_nonneg_left hb (show (0:ℤ) ≤ 4^(j+1) by positivity),
      mul_le_mul_of_nonneg_left h₂ (show (0:ℤ) ≤ 3^s by positivity)]
  rw [←hr,pow_add]
  exact Int.modEq_iff_dvd.mpr ⟨a*3^(i+z),by rw [hq]; ring⟩

theorem charge_mask (hr : s+(i+z)=r)
    (hk : 4^j*k ≡ u [ZMOD 3^s]) (hu : |u| ≤ 3^s) :
    charge s k ≤ mask u r j z i := by
  unfold mask
  split
  · exact (charge_bound _ _).2
  next h =>
    have hh : ¬ Muted s k :=
      fun hm => h (.inr (quiet_of_muted (le_of_not_gt fun hj => h (.inl hj)) hr hk hu hm))
    rw [charge,if_neg hh]

end Bounds.Tao
