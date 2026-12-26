import Bounds.LadderTaoLong

/-! The paired argument permits a missing final block of E trits.
The comparison must stop above this block. -/
noncomputable section
namespace Bounds.Tao
open scoped Classical

structure Loose (E : ℕ) (F : ℕ → ℤ → ℝ) : Prop where
  range : ∀ r k, 0 ≤ F r k ∧ F r k ≤ 1
  base : ∀ r ≤ E+1, ∀ k, F r k = 1
  periodic : ∀ {r k l}, k ≡ l [ZMOD 3^r] → F r k = F r l
  step : ∀ {r k a}, E+2 ≤ r → 4*a ≡ k [ZMOD 3^r] →
    F r k ≤ (F r a + 2*charge r k*F (r-1) a + F (r-2) a)/4


def Decay : Prop :=
  ∀ A : ℕ, ∃ B : ℕ, 0 < B ∧ ∃ C : ℝ, 0<C ∧
    ∀ (E r : ℕ) (F : ℕ → ℤ → ℝ), Loose E F → B*E ≤ r →
      ∀ k, ¬ 3 ∣ k → (r+1:ℝ)^A * F r k ≤ C

variable {E : ℕ}
variable {F : ℕ → ℤ → ℝ} {B : ℝ}
variable {s r i j z p d : ℕ} {k u a : ℤ}

theorem Loose.plain (h : Loose E F) (r : ℕ) (a : ℤ) :
    F r (4*a) ≤ (F r a + 2*F (r-1) a + F (r-2) a)/4 := by
  by_cases hr : E+2 ≤ r
  · apply (h.step hr (Int.ModEq.refl _)).trans
    linarith only [mul_le_mul_of_nonneg_right (charge_bound r (4*a)).2 (h.range (r-1) a).1]
  rw [h.base _ (by omega),h.base _ (by omega),h.base _ (by omega),h.base _ (by omega)]
  norm_num

theorem Loose.unroll (h : Loose E F) (r d : ℕ) (u : ℤ) :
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


theorem Loose.compare (h : Loose E F)
    (h₀ : E+2*p ≤ s) (hr : s+(i+z)=r)
    (hk : ¬ 3 ∣ k) (he : 4^j*k ≡ u [ZMOD 3^s])
    (hu : |u| ≤ 3^(s-2*p)) (hs : Cap F s (2*p) B) :
    F s k ≤ B*march (mask u r) p j z i := by
  induction p generalizing s j z k with
  | zero =>
    rw [march,mul_one]
    exact hs _ _ le_rfl (by omega) hk
  | succ p ih =>
    obtain ⟨a,ha⟩ := quarter s k
    have hp : E+2 ≤ s := by omega
    have ha' := primitive (by omega) hk ha
    have hc := charge_mask hr he
      (hu.trans (pow_le_pow_right₀ (by decide) (Nat.sub_le ..)))
    have step (b : ℕ) (hb : b ≤ 2) :
        F (s-b) a ≤ B*march (mask u r) p (j+1) (z+b) i := by
      apply ih (by omega) (by omega) ha'
      · rw [pow_succ,mul_assoc]
        exact ((ha.mul_left _).trans he).of_dvd (pow_dvd_pow _ (Nat.sub_le ..))
      · exact hu.trans (pow_le_pow_right₀ (by decide) (by omega))
      exact hs.incl (Nat.sub_le ..) (by omega)
    have h₁ := step 0 (by decide)
    simp only [Nat.sub_zero,Nat.add_zero] at h₁
    have h₂ := mul_le_mul hc (step 1 (by decide)) (h.range _ _).1
      ((charge_bound s k).1.trans hc)
    rw [march]
    apply (h.step hp ha).trans
    linarith only [h₁,h₂,step 2 le_rfl]

theorem Loose.short (h : Loose E F)
    (h₀ : E+2*(d+1) ≤ s) (hk : ¬ 3 ∣ k)
    (hc : 2*|k| ≤ 3^s) (hd : ¬ 4^(d+1) ∣ k)
    (hs : Cap F s (2*(d+1)) B) :
    F s k ≤ rent*B := by
  induction d generalizing s k
  case' succ d ih => skip
  all_goals
    have hb : E+2 ≤ s := by omega
    by_cases hm : Muted s k
    all_goals try
      obtain ⟨a,ha⟩ := quarter s k
      have ha' := primitive (by omega) hk ha
      apply (h.step hb ha).trans
      rw [charge,if_neg hm]
      unfold rent atten
      linarith only [hs s a le_rfl (by omega) ha',hs (s-1) a (by omega) (by omega) ha',
        hs (s-2) a (by omega) (by omega) ha']
  all_goals
      obtain ⟨a,ha,hq⟩ := hm
      have he : 4*a = k := by
        apply equal_of_close ha
        have hx : |k-4*a| ≤ |k|+4*|a| := by
          simpa [abs_mul] using abs_sub k (4*a)
        linarith only [hx,hq,hc,show 0 < (3:ℤ)^s by positivity]
  all_goals try exact False.elim (hd ⟨a,by rw [pow_one,he]⟩)
  ·   have ha' := primitive (by omega) hk ha
      have hi : ¬ 4^(d+1) ∣ a := by
        intro hx
        exact hd (by rw [←he,pow_succ']; exact mul_dvd_mul_left _ hx)
      have each (b : ℕ) (h : b ≤ 2) : F (s-b) a ≤ rent*B := by
        apply ih (by omega) ha' _ hi (hs.incl (by omega) (by omega))
        have ht : (3:ℤ)^s ≤ 3^(s-b)*3^2 := by
          rw [←pow_add]
          exact pow_le_pow_right₀ (by decide) (by omega)
        linarith only [ht,hq,abs_nonneg a]
      have h₁ := each 0 (by decide)
      rw [Nat.sub_zero] at h₁
      apply (h.step hb ha).trans
      rw [charge,if_pos ⟨a,ha,hq⟩]
      linarith only [h₁,each 1 (by decide),each 2 le_rfl]

end Bounds.Tao
