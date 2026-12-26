import Bounds.LadderTaoLong

/-!
# Super-polynomial decay for the paired envelope

Choose a sufficiently large constant valuation threshold. Large
valuations are handled by mixing. At small valuations one discount
is enough at large trit precision. The weighted maximum argument
closes both cases uniformly.
-/

noncomputable section
namespace Bounds.Tao
open Filter

theorem envelope_bound (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ F, Envelope F →
      ∀ (r : ℕ) (k : ℤ), ¬ 3 ∣ k → (r+1:ℝ)^A * F r k ≤ C := by
  obtain ⟨D,hD⟩ := eventually_atTop.1 (long A)
  obtain ⟨x,β,_,hβ,hβ',h₁,r₀,hr₀,h₂⟩ := fixed_cost A (2*(D+1))
  refine ⟨W A r₀,W_pos ..,?_⟩
  intro F h
  apply weighted_max A r₀ hβ' h
  intro R C hm r hr hl k hk
  obtain ⟨a,ha,hc⟩ := center k r
  rw [←h.periodic ha]
  have ht : 0 < r := by omega
  have ha' : ¬ 3 ∣ a := fun he =>
    hk ((ha.of_dvd (dvd_pow_self _ ht.ne')).dvd_iff.mp he)
  obtain ⟨d,u,hu,hu₄,hu₃⟩ := remove_four ha'
  rcases le_or_gt D d with hd|hd
  · subst a
    exact (hD d hd h hm hr hu₃ hu₄ hc).trans (mul_le_mul_of_nonneg_right hβ hm.1)
  have hn : ¬ 4^(d+1) ∣ a := by
    rw [hu,pow_succ]
    exact fun ht => hu₄ ((mul_dvd_mul_iff_left (by positivity)).mp ht)
  have h₃ := h.short (by omega : 2*(d+1) ≤ r) ha' hc hn
    (hm.cap hr le_rfl (fun b _ hb => h₂ r hl b (by omega)))
  apply (mul_le_mul_of_nonneg_left h₃ (W_pos ..).le).trans
  calc
    _ = rent*x^A*C := by
      rw [show W A r * (rent * (C/W A r*x^A)) = rent*x^A*(W A r*(C/W A r)) by ring,
        mul_div_cancel₀ _ (W_pos ..).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ hm.1

#print axioms envelope_bound
end Bounds.Tao
