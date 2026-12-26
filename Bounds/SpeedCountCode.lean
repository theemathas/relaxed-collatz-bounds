import Bounds.SpeedCountDef

/-! Coding a nondecreasing path by a subset and extracting a spaced
subfamily from its successes. -/

noncomputable section
namespace Bounds.Speed
open Finset
open scoped Classical

variable {C R m d : ℕ} {P : ℕ → ℕ → ℕ → Prop}

def Spaced (d : ℕ) (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → i + d ≤ j

theorem extract_spaced (hd : 0 < d) (s : Finset ℕ) :
    ∃ t ⊆ s, Spaced d t ∧ s.card ≤ d * t.card := by
  let F b := s.filter fun i => i % d = b
  obtain ⟨a, _, ha⟩ := exists_max_image (range d) (fun b => (F b).card)
    ⟨0, mem_range.mpr hd⟩
  refine ⟨F a, filter_subset _ _, ?_, ?_⟩
  · intro i hi j hj h
    have hmod : i ≡ j [MOD d] := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have hdiv : d ∣ j - i := by
      have hh := hmod.dvd
      rw [← Int.ofNat_sub h.le] at hh
      exact_mod_cast hh
    have := Nat.le_of_dvd (by omega) hdiv
    omega
  · calc
      _ = ∑ b ∈ range d, (F b).card :=
        card_eq_sum_card_fiberwise (f := fun i => i % d) fun _ _ =>
          mem_range.mpr (Nat.mod_lt _ hd)
      _ ≤ ∑ _b ∈ range d, (F a).card := sum_le_sum ha
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]

def encode (m : ℕ) (f : ℕ → ℕ) : Finset ℕ := (range m).image fun i => f i + i

theorem encode_subset {f : ℕ → ℕ} (hf : ∀ i, f i ≤ C * m) :
    encode m f ⊆ range ((C+1)*m) := by
  intro u hu
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  rw [mem_range, Nat.succ_mul]
  exact Nat.add_lt_add_of_le_of_lt (hf _) (mem_range.mp hi)

private lemma compare_code {f g : ℕ → ℕ} (hg : Monotone g)
    (he : encode m f = encode m g) {i : ℕ} (hi : i < m)
    (h : ∀ j < i, f j = g j) (hf : Monotone f) : g i ≤ f i := by
  have hm : f i + i ∈ encode m g := he ▸ mem_image_of_mem _ (mem_range.mpr hi)
  obtain ⟨j, hj, heq⟩ := mem_image.mp hm
  change g j + j = f i + i at heq
  rcases lt_or_ge j i with hj | hj
  · have := hf hj.le
    rw [h _ hj] at this
    omega
  · have := hg hj
    omega

theorem encode_inj {f g : ℕ → ℕ} (hf : Monotone f) (hg : Monotone g)
    (he : encode m f = encode m g) (i : ℕ) (hi : i < m) : f i = g i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    exact le_antisymm (compare_code hf he.symm hi (fun j hj => (ih j hj (by omega)).symm) hg)
      (compare_code hg he hi (fun j hj => ih j hj (by omega)) hf)

def codes (C m : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  (range ((C+1)*m)).powerset ×ˢ (range m).powerset

theorem codes_card (C m : ℕ) : (codes C m).card = 2 ^ ((C+2)*m) := by
  simp only [codes, card_product, card_powerset, card_range, ← pow_add]
  rw [show (C+2)*m = (C+1)*m + m by ring]

def Matches (C R d m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (c : Finset ℕ × Finset ℕ) (x : ℕ) :=
  ∃ f : ℕ → ℕ, Monotone f ∧ (∀ i, f i ≤ C*m) ∧ encode m f = c.1 ∧
    Spaced d c.2 ∧ m ≤ R * (d * c.2.card) ∧ ∀ i ∈ c.2, P i (f i) x

theorem many_codes (hd : 0 < d) {x : ℕ} (hx : Many C R m P x) :
    ∃ c ∈ codes C m, Matches C R d m P c x := by
  obtain ⟨f, hf, hb, h⟩ := hx
  obtain ⟨s, hs, hd', hm⟩ := extract_spaced hd ((range m).filter (fun i => P i (f i) x))
  exact ⟨(encode m f, s), mem_product.mpr ⟨mem_powerset.mpr (encode_subset hb),
    mem_powerset.mpr (hs.trans (filter_subset _ _))⟩,
    f, hf, hb, rfl, hd', h.trans (Nat.mul_le_mul_left R hm),
    fun i hi => (mem_filter.mp (hs hi)).2⟩

end Bounds.Speed
