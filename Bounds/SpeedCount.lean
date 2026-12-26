import Bounds.SpeedCountConditional

/-! A union bound for high success counts along arbitrary nondecreasing
choice sequences. The choices may depend on the entire input. -/

noncomputable section
namespace Bounds.Speed
open Finset Bounds.Density Real
open scoped Classical

variable {C R d m B : ℕ}

private lemma mass_cover {α : Type} {N : ℕ} {F : ℕ → Prop} {s : Finset α}
    {G : α → ℕ → Prop} {A : ℝ} (h : ∀ x, F x → ∃ c ∈ s, G c x)
    (hg : ∀ c ∈ s, mass N (G c) ≤ A) : mass N F ≤ s.card * A := by
  calc
    _ ≤ ∑ c ∈ s, mass N (G c) := by
      simp_rw [mass_eq]
      rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      split
      next hx =>
        obtain ⟨c, hc, he⟩ := h x hx
        apply le_trans _ (single_le_sum (f := fun j => if G j x then (1:ℝ) else 0)
          (fun j _ => by dsimp; split <;> norm_num) hc)
        simp [he]
      next => exact sum_nonneg fun _ _ => by split <;> norm_num
    _ ≤ _ := by simpa [nsmul_eq_mul] using sum_le_card_nsmul s (fun c => mass N (G c)) A hg

private lemma cost (C R d m : ℕ) {k : ℕ} (hk : m ≤ R * (d * k)) :
    exp (-((C:ℝ)+2+R) * R * d) ^ k ≤ exp (-((C:ℝ)+2+R) * m) := by
  rw [← exp_nat_mul]
  apply exp_monotone
  have h : (m:ℝ) ≤ R * ((d:ℝ) * k) := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ C+2+R)]

private lemma absorb (C m B R : ℕ) :
    ((codes C m).card:ℝ) * ((2:ℝ)^B * exp (-((C:ℝ)+2+R) * m)) ≤
      (2:ℝ)^B * exp (-(R:ℝ) * m) := by
  rw [codes_card, Nat.cast_pow, Nat.cast_ofNat, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h _) (exp_pos _).le).trans
  rw [← exp_nat_mul, ← exp_add]
  push_cast
  exact le_of_eq (by congr 1; ring)

/-- A finite concentration estimate. A test may use all earlier bits of
the input. Its conditional success bound must hold for each prefix.
The existentially chosen path itself need not be predictable. -/
theorem many_rare (C R d : ℕ) (hd : 0 < d) (hr : 0 < R) :
    ∃ ε t : ℝ, 0 < ε ∧ 0 < t ∧
      ∀ (m w B : ℕ) (P : ℕ → ℕ → ℕ → Prop) (lo : ℕ → ℕ → ℕ),
        (∀ i < m, ∀ u ≤ C*m, lo i u + w ≤ B) →
        (∀ i j u v, i+d ≤ j → u ≤ v → lo i u + w ≤ lo j v) →
        (∀ i u x, P i u (x % 2^(lo i u+w)) ↔ P i u x) →
        (∀ i u x, mass (2^w) (fun y => P i u (x+2^(lo i u)*y)) ≤ (2:ℝ)^w * ε) →
        mass (2^B) (Many C R m P) ≤ (2:ℝ)^B * exp (-t*m) := by
  let ε := exp (-((C:ℝ)+2+R) * R * d)
  have hε : 0 < ε := exp_pos _
  refine ⟨ε, R, hε, by exact_mod_cast hr, ?_⟩
  intro m w B P lo hb hs hp hh
  apply le_trans _ (absorb C m B R)
  apply mass_cover (G := Matches C R d m P) (fun _ => many_codes hd)
  intro c hc
  by_cases ex : ∃ x, Matches C R d m P c x
  · obtain ⟨x, f, hf, hfc, he, hspace, hsize, _⟩ := ex
    have h₂ : c.2 ⊆ range m := mem_powerset.mp (mem_product.mp hc).2
    apply le_trans _ (mul_le_mul_of_nonneg_left (cost C R d m hsize) (by positivity : 0 ≤ (2:ℝ)^B))
    apply le_trans _ (spaced_mass hε.le hs hp hh hf hspace
      (fun i hi => hb i (mem_range.mp (h₂ hi)) _ (hfc i)))
    apply mass_mono le_rfl
    rintro y _ ⟨g, hg, _, he', _, _, hy⟩ i hi
    rw [encode_inj hf hg (he.trans he'.symm) i (mem_range.mp (h₂ hi))]
    exact hy i hi
  · rw [mass_zero (fun x _ hx => ex ⟨x, hx⟩)]
    positivity

end Bounds.Speed
