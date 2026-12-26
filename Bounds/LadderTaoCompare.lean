import Bounds.LadderTaoFrame

/-!
# Comparing a string of pairs with the residue masks
-/

noncomputable section
namespace Bounds.Tao
open scoped Classical

variable {F : ℕ → ℤ → ℝ} {B : ℝ}
variable {s r i j z p d : ℕ} {k u a : ℤ}

def Cap (F : ℕ → ℤ → ℝ) (s p : ℕ) (B : ℝ) : Prop :=
  ∀ b k, b ≤ s → s ≤ b+p → ¬ 3 ∣ k → F b k ≤ B

theorem Cap.incl {m n : ℕ} (h : Cap F s p B)
    (hm : m ≤ s) (hn : s+n ≤ m+p) : Cap F m n B := by
  intro b k hb ht
  exact h b k (by omega) (by omega)

theorem Envelope.compare (h : Envelope F)
    (h₀ : 2*p ≤ s) (hr : s+(i+z)=r)
    (hk : ¬ 3 ∣ k) (he : 4^j*k ≡ u [ZMOD 3^s])
    (hu : |u| ≤ 3^(s-2*p)) (hs : Cap F s (2*p) B) :
    F s k ≤ B*march (mask u r) p j z i := by
  induction p generalizing s j z k with
  | zero =>
    rw [march,mul_one]
    exact hs _ _ le_rfl (by omega) hk
  | succ p ih =>
    obtain ⟨a,ha⟩ := quarter s k
    have hp : 2 ≤ s := by omega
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

def rent : ℝ := (1+atten)/2

theorem Envelope.short (h : Envelope F)
    (h₀ : 2*(d+1) ≤ s) (hk : ¬ 3 ∣ k)
    (hc : 2*|k| ≤ 3^s) (hd : ¬ 4^(d+1) ∣ k)
    (hs : Cap F s (2*(d+1)) B) :
    F s k ≤ rent*B := by
  induction d generalizing s k
  case' succ d ih => skip
  all_goals
    have hb : 2 ≤ s := by omega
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
