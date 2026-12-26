import Bounds.LadderTaoCompare

/-!
# The weighted maximum argument

Use a bound C for the weighted majorant through a fixed precision.
Passing to smaller precision costs only a power of the ratio of the two
precisions. A strict gain above a fixed threshold removes dependence on
the original precision.
-/

noncomputable section
namespace Bounds.Tao
open Filter
open scoped Topology

variable {F : ℕ → ℤ → ℝ} {A R r s p : ℕ} {C x β : ℝ}

def W (A r : ℕ) : ℝ := (r+1:ℝ)^A

theorem W_pos (A r : ℕ) : 0 < W A r := by unfold W; positivity

def Maximum (F : ℕ → ℤ → ℝ) (A R : ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ s ≤ R, ∀ k, ¬ 3 ∣ k → W A s * F s k ≤ C

theorem Maximum.cap (h : Maximum F A R C) (hr : r ≤ R)
    (hs : s ≤ r)
    (hcost : ∀ b : ℕ, b ≤ s → s ≤ b+p → (r:ℝ)+1 ≤ x*((b:ℝ)+1)) :
    Cap F s p (C/W A r*x^A) := by
  intro b k hb hp hk
  have hu : W A r ≤ x^A*W A b := by
    rw [W,W,←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hcost b hb hp) A
  have hm := h.2 b (hb.trans (hs.trans hr)) k hk
  have h₁ : F b k ≤ C / W A b := (le_div_iff₀' (W_pos ..)).mpr hm
  apply h₁.trans
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (W_pos ..) (W_pos ..)).mpr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hu h.1

theorem weighted_max (A r₀ : ℕ) (hβ : β < 1)
    (h : Envelope F)
    (drop : ∀ R C, Maximum F A R C → ∀ r ≤ R, r₀ ≤ r →
      ∀ k, ¬ 3 ∣ k → W A r * F r k ≤ β*C) :
    ∀ r k, ¬ 3 ∣ k → W A r * F r k ≤ W A r₀ := by
  intro R l hl
  let S : Set ℝ := {t | t=0 ∨ ∃ s ≤ R, ∃ k, ¬ 3 ∣ k ∧ t = W A s * F s k}
  have s₀ : (0:ℝ) ∈ S := .inl rfl
  have h₁ (s u : ℕ) (hs : s ≤ u) (k : ℤ) :
      W A s * F s k ≤ W A u := by
    apply (mul_le_of_le_one_right (W_pos ..).le (h.range s k).2).trans
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hs) _
  have hu : BddAbove S := by
    refine ⟨W A R,?_⟩
    rintro t (rfl|⟨s,hs,k,_,rfl⟩)
    · exact (W_pos ..).le
    exact h₁ _ _ hs k
  let C := sSup S
  have hm : Maximum F A R C :=
    ⟨le_csSup hu s₀,fun s hs k hk => le_csSup hu (.inr ⟨s,hs,k,hk,rfl⟩)⟩
  apply (hm.2 _ le_rfl l hl).trans
  have ht : C ≤ max (W A r₀) (β*C) := by
    apply csSup_le ⟨0,s₀⟩
    rintro t (rfl|⟨s,hs,k,hk,rfl⟩)
    · exact le_max_of_le_left (W_pos ..).le
    rcases le_total r₀ s with h₂|h₂
    · exact le_max_of_le_right (drop R C hm s hs h₂ k hk)
    exact le_max_of_le_left (h₁ s r₀ h₂ k)
  by_contra! hv
  rcases le_max_iff.mp ht with hc|hc
  · exact hv.not_ge hc
  exact hc.not_gt (mul_lt_of_lt_one_left ((W_pos ..).trans hv) hβ)

theorem fixed_cost (A K : ℕ) : ∃ x β : ℝ, 1 ≤ x ∧ 1/2 ≤ β ∧ β < 1 ∧
    rent*x^A ≤ β ∧ ∃ r₀ : ℕ, K ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
      ∀ b : ℕ, r ≤ b+K → (r:ℝ)+1 ≤ x*((b:ℝ)+1) := by
  let β := (1+rent)/2
  have h₁ : 1/2 ≤ β := by norm_num [β,rent,atten]
  have h₂ : β < 1 := by norm_num [β,rent,atten]
  have ht : Continuous (fun x : ℝ => rent*x^A) := continuous_const.mul (continuous_id.pow _)
  have he : ∀ᶠ x : ℝ in 𝓝 (1:ℝ), rent*x^A < β :=
    ht.continuousAt.eventually (gt_mem_nhds (by norm_num [β,rent,atten]))
  obtain ⟨x,hx,h⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨m,hm⟩ := exists_nat_gt ((K:ℝ)/(x-1))
  refine ⟨x,β,hx.le,h₁,h₂,h.le,m+K,by omega,?_⟩
  intro r hr b hb
  have hu := (div_lt_iff₀ (by linarith only [hx] : 0 < x-1)).mp hm
  have hl : (m:ℝ) ≤ b := by exact_mod_cast (show m ≤ b by omega)
  have hh : (r:ℝ) ≤ b+K := by exact_mod_cast hb
  linarith only [hu,hh,hx,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hx.le)]

end Bounds.Tao
