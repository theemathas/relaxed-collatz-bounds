import Bounds.SpeedCount

/-! Simultaneously encode two nondecreasing counters. A fixed pair of
codes incurs no additional loss in the conditional probability. -/

noncomputable section
namespace Bounds.Price
open Finset Speed Density Real
open scoped Classical

def Many (C R m : ℕ) (P : ℕ → ℕ → ℕ → ℕ → Prop) (x : ℕ) : Prop :=
  ∃ f g : ℕ → ℕ, Monotone f ∧ Monotone g ∧ (∀ i, f i ≤ C*m) ∧ (∀ i, g i ≤ C*m) ∧
    m ≤ R * ((range m).filter (fun i => P i (f i) (g i) x)).card

variable {C R d m B : ℕ}

private def pairCodes (C m : ℕ) := (range ((C+1)*m)).powerset ×ˢ codes C m

private lemma pair_card (C m : ℕ) : (pairCodes C m).card = 2^((C+C+3)*m) := by
  rw [pairCodes,card_product,card_powerset,card_range,codes_card,← pow_add]
  congr 1
  ring

private def Match (C R d m : ℕ) (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (c : Finset ℕ × Finset ℕ × Finset ℕ) (x : ℕ) :=
  ∃ g : ℕ → ℕ, Monotone g ∧ (∀ i, g i ≤ C*m) ∧ encode m g = c.1 ∧
    Matches C R d m (fun i u => P i u (g i)) c.2 x

private lemma cover {P : ℕ → ℕ → ℕ → ℕ → Prop} (hd : 0 < d) {x : ℕ}
    (h : Many C R m P x) : ∃ c ∈ pairCodes C m, Match C R d m P c x := by
  obtain ⟨f,g,hf,hg,bf,bg,h⟩ := h
  obtain ⟨c,hc,he⟩ := many_codes (C:=C) (P:=fun i u => P i u (g i)) (m:=m) (R:=R)
    (x:=x) hd ⟨f,hf,bf,h⟩
  exact ⟨(encode m g,c),mem_product.mpr ⟨mem_powerset.mpr (encode_subset bg),hc⟩,
    g,hg,bg,rfl,he⟩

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
    exp (-((C:ℝ)+C+3+R) * R * d) ^ k ≤ exp (-((C:ℝ)+C+3+R) * m) := by
  rw [← exp_nat_mul]
  apply exp_monotone
  have h : (m:ℝ) ≤ R * ((d:ℝ) * k) := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ C+C+3+R)]

private lemma absorb (C m B R : ℕ) :
    ((pairCodes C m).card:ℝ) * ((2:ℝ)^B * exp (-((C:ℝ)+C+3+R) * m)) ≤
      (2:ℝ)^B * exp (-(R:ℝ) * m) := by
  rw [pair_card, Nat.cast_pow, Nat.cast_ofNat, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h _) (exp_pos _).le).trans
  rw [← exp_nat_mul, ← exp_add]
  push_cast
  exact le_of_eq (by congr 1; ring)

theorem many_rare (C R d : ℕ) (hd : 0 < d) (hr : 0 < R) :
    ∃ ε t : ℝ, 0 < ε ∧ 0 < t ∧
      ∀ (m w B : ℕ) (P : ℕ → ℕ → ℕ → ℕ → Prop) (lo : ℕ → ℕ → ℕ → ℕ),
        (∀ i < m, ∀ u ≤ C*m, ∀ v ≤ C*m, lo i u v + w ≤ B) →
        (∀ i j u v a b, i+d ≤ j → u ≤ v → a ≤ b → lo i u a + w ≤ lo j v b) →
        (∀ i u v x, P i u v (x % 2^(lo i u v+w)) ↔ P i u v x) →
        (∀ i u v x, mass (2^w) (fun y => P i u v (x+2^(lo i u v)*y)) ≤ (2:ℝ)^w * ε) →
        mass (2^B) (Many C R m P) ≤ (2:ℝ)^B * exp (-t*m) := by
  let ε := exp (-((C:ℝ)+C+3+R) * R * d)
  have hε : 0 < ε := exp_pos _
  refine ⟨ε, R, hε, by exact_mod_cast hr, ?_⟩
  intro m w B P lo hb hs hp hh
  apply le_trans _ (absorb C m B R)
  apply mass_cover (G := Match C R d m P) (fun _ => cover hd)
  intro c hc
  by_cases ex : ∃ x, Match C R d m P c x
  · obtain ⟨x,g,hg,hgc,hge,f,hf,hfc,he,hspace,hsize,_⟩ := ex
    have h₂ : c.2.2 ⊆ range m := mem_powerset.mp (mem_product.mp (mem_product.mp hc).2).2
    apply le_trans _ (mul_le_mul_of_nonneg_left (cost C R d m hsize) (by positivity : 0 ≤ (2:ℝ)^B))
    apply le_trans _ (spaced_mass (P:=fun i u => P i u (g i))
      (lo:=fun i u => lo i u (g i)) (w:=w) hε.le
      (fun i j u v hij huv => hs i j u v _ _ hij huv (hg (by omega)))
      (fun i u => hp i u _) (fun i u => hh i u _) hf hspace
      (fun i hi => hb i (mem_range.mp (h₂ hi)) _ (hfc i) _ (hgc i)))
    apply mass_mono le_rfl
    rintro y _ ⟨G,hG,_,hge',F,hF,_,he',_,_,hy⟩ i hi
    rw [encode_inj hf hF (he.trans he'.symm) i (mem_range.mp (h₂ hi)),
      encode_inj hg hG (hge.trans hge'.symm) i (mem_range.mp (h₂ hi))]
    exact hy i hi
  · rw [mass_zero (fun x _ hx => ex ⟨x,hx⟩)]
    positivity

end Bounds.Price
