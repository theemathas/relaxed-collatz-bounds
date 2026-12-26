import Bounds.PriceCount

/-!
# A dyadic bound for two monotone counters

Charge one bit for each potential cut, two monotone codes, and
a final factor of 2^m. Thus an integer threshold suffices.
-/

namespace Bounds.Price.Certificate
open Density Finset
open Speed (codes codes_card encode encode_inj encode_subset Spaced extract_spaced spaced_mass)
open scoped Classical

def cost (B d : ℕ) := (2*B+4)*2*d

private def book (B m : ℕ) := (range ((B+1)*m)).powerset ×ˢ codes B m

private theorem size (B m : ℕ) : (book B m).card = 2^((2*B+3)*m) := by
  rw [book,card_product,card_powerset,card_range,codes_card,←pow_add]
  congr 1
  ring

private def Valid (B d m : ℕ) (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (c : Finset ℕ × Finset ℕ × Finset ℕ) (x : ℕ) :=
  ∃ f g : ℕ → ℕ, Monotone f ∧ Monotone g ∧ (∀ i, f i ≤ B*m) ∧ (∀ i, g i ≤ B*m) ∧
    encode m f = c.1 ∧ encode m g = c.2.1 ∧ Spaced d c.2.2 ∧
    m ≤ 2*(d*c.2.2.card) ∧ ∀ i ∈ c.2.2, P i (f i) (g i) x

variable {B m d D w : ℕ}

private theorem cover {P : ℕ → ℕ → ℕ → ℕ → Prop} (hd : 0 < d) {x : ℕ}
    (h : Many B 2 m P x) : ∃ c ∈ book B m, Valid B d m P c x := by
  obtain ⟨f,g,hf,hg,bf,bg,h⟩ := h
  obtain ⟨s,hs,hd',hm⟩ := extract_spaced hd
    ((range m).filter (fun i => P i (f i) (g i) x))
  exact ⟨(encode m f,encode m g,s),mem_product.mpr ⟨mem_powerset.mpr (encode_subset bf),
    mem_product.mpr ⟨mem_powerset.mpr (encode_subset bg),
      mem_powerset.mpr (hs.trans (filter_subset _ _))⟩⟩,
    f,g,hf,hg,bf,bg,rfl,rfl,hd',h.trans (Nat.mul_le_mul_left 2 hm),
    fun _ hi => (mem_filter.mp (hs hi)).2⟩

private theorem expense {k : ℕ} (hk : m ≤ 2*(d*k)) :
    ((1:ℝ)/2^cost B d)^k ≤ 1/2^((2*B+4)*m) := by
  rw [div_pow,one_pow,←pow_mul]
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  unfold cost
  simp only [mul_assoc]
  exact Nat.mul_le_mul_left _ hk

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

theorem many_bound (hd : 0 < d) (P : ℕ → ℕ → ℕ → ℕ → Prop) (lo : ℕ → ℕ → ℕ → ℕ)
    (hfin : ∀ i < m, ∀ u ≤ B*m, ∀ v ≤ B*m, lo i u v + w ≤ D)
    (hspace : ∀ i j u v a b, i+d ≤ j → u ≤ v → a ≤ b → lo i u a + w ≤ lo j v b)
    (hp : ∀ i u v x, P i u v (x % 2^(lo i u v+w)) ↔ P i u v x)
    (hh : ∀ i u v x, mass (2^w) (fun y => P i u v (x+2^(lo i u v)*y)) ≤
      (2:ℝ)^w * (1/2^cost B d)) :
    mass (2^D) (Many B 2 m P) ≤ (2:ℝ)^D * (1/2^m) := by
  have hb (c : Finset ℕ × Finset ℕ × Finset ℕ) (hc : c ∈ book B m) :
      mass (2^D) (Valid B d m P c) ≤ (2:ℝ)^D * (1/2^((2*B+4)*m)) := by
    by_cases ex : ∃ x, Valid B d m P c x
    swap
    · rw [mass_zero (fun x _ hx => ex ⟨x,hx⟩)]
      positivity
    obtain ⟨_,f,g,hf,hg,bf,bg,ef,eg,hs,hn,-⟩ := ex
    have hsub : c.2.2 ⊆ range m :=
      mem_powerset.mp (mem_product.mp (mem_product.mp hc).2).2
    have hd' := fun i hi => hfin i (mem_range.mp (hsub hi)) _ (bf i) _ (bg i)
    have hm := spaced_mass (P:=fun i u => P i u (g i)) (lo:=fun i u => lo i u (g i))
      (w:=w) (ε:=(1:ℝ)/2^cost B d) (by positivity)
      (fun i j u v hi hu => hspace i j u v _ _ hi hu (hg (by omega)))
      (fun i u => hp i u _) (fun i u => hh i u _) hf hs hd'
    refine le_trans ?_ (hm.trans (mul_le_mul_of_nonneg_left (expense hn) (by positivity)))
    apply mass_mono le_rfl
    rintro y _ ⟨F,G,hF,hG,-,-,eF,eG,-,-,hy⟩ i hi
    rw [encode_inj hf hF (ef.trans eF.symm) i (mem_range.mp (hsub hi)),
      encode_inj hg hG (eg.trans eG.symm) i (mem_range.mp (hsub hi))]
    exact hy i hi
  refine (collect _ _ (fun _ => cover hd) hb).trans ?_
  rw [size,Nat.cast_pow,Nat.cast_ofNat,
    show (2*B+4)*m = (2*B+3)*m+m by ring,pow_add]
  field_simp
  exact le_rfl

end Bounds.Price.Certificate
