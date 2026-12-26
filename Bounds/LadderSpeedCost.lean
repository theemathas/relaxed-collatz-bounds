import Bounds.SpeedCount

/-!
# An explicit integer cost for the monotone selection bound

This version uses only powers of two. Its threshold is suitable
for use in a rational lower certificate.
-/

namespace Bounds.Speed.Certificate
open Density Finset
open scoped Classical

/-- Required negative binary log of the conditional success bound. -/
def cost (B d : ℕ) : ℕ := (B+3)*2*d

private theorem collect {α : Type} (s : Finset α) {N : ℕ} {P : ℕ → Prop}
    (Q : α → ℕ → Prop) (h : ∀ x, P x → ∃ c ∈ s, Q c x)
    {z : ℝ} (hz : ∀ c ∈ s, mass N (Q c) ≤ z) : mass N P ≤ s.card * z := by
  have hsub : (range N).filter P ⊆ s.biUnion (fun c => (range N).filter (Q c)) := by
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨c,hc,hq⟩ := h x hp
    exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨hx,hq⟩⟩
  calc
    _ ≤ ∑ c ∈ s, mass N (Q c) := by
      unfold mass
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ _c ∈ s, z := sum_le_sum hz
    _ = _ := by simp

private theorem price {k m B d : ℕ} (hk : m ≤ 2*(d*k)) :
    ((1:ℝ)/2^cost B d)^k ≤ 1/2^((B+3)*m) := by
  rw [div_pow,one_pow,← pow_mul]
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  unfold cost
  simp only [mul_assoc]
  exact Nat.mul_le_mul_left _ hk

/-- At least half the tests succeed along one adaptive path. -/
theorem many_bound {B d m w D : ℕ} (hd : 0 < d)
    (P : ℕ → ℕ → ℕ → Prop) (lo : ℕ → ℕ → ℕ)
    (hfin : ∀ i < m, ∀ u ≤ B*m, lo i u + w ≤ D)
    (hspace : ∀ i j u v, i+d ≤ j → u ≤ v → lo i u + w ≤ lo j v)
    (hp : ∀ i u x, P i u (x % 2^(lo i u+w)) ↔ P i u x)
    (hh : ∀ i u x, mass (2^w) (fun y => P i u (x+2^(lo i u)*y)) ≤
      (2:ℝ)^w * (1/2^cost B d)) :
    mass (2^D) (Many B 2 m P) ≤ (2:ℝ)^D * (1/2^m) := by
  have hcode (c : Finset ℕ × Finset ℕ) (hc : c ∈ codes B m) :
      mass (2^D) (Matches B 2 d m P c) ≤ (2:ℝ)^D * (1/2^((B+3)*m)) := by
    by_cases ex : ∃ x, Matches B 2 d m P c x
    swap
    · rw [mass_zero (fun x _ hx => ex ⟨x,hx⟩)]
      positivity
    obtain ⟨x,f,hf,hb,he,hs,hn,-⟩ := ex
    have hsub : c.2 ⊆ range m := mem_powerset.mp (mem_product.mp hc).2
    have hD := fun i hi => hfin i (mem_range.mp (hsub hi)) _ (hb i)
    have h₁ := spaced_mass (by positivity) hspace hp hh hf hs hD
    refine le_trans ?_ (h₁.trans (mul_le_mul_of_nonneg_left (price hn) (by positivity)))
    apply mass_mono le_rfl
    rintro y _ ⟨g,hg,-,he',-,-,hy⟩ i hi
    rw [encode_inj hf hg (he.trans he'.symm) i (mem_range.mp (hsub hi))]
    exact hy i hi
  refine (collect _ _ (fun _ => many_codes hd) hcode).trans ?_
  rw [codes_card,Nat.cast_pow,Nat.cast_ofNat,
    show (B+3)*m = (B+2)*m+m by ring,pow_add]
  field_simp
  exact le_rfl

end Bounds.Speed.Certificate
