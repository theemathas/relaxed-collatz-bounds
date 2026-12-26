import Bounds.RejoinMass
import Bounds.RejoinEasy

/-! Pointwise comparison of lower-tail probabilities with or without
conditioning on the first i bits, at every threshold t. -/
noncomputable section
namespace Bounds.Rejoin
open Density

/-- The finite displacement condition would suffice with the same
absolute E for all horizon lengths. -/
def Return (n E : ℕ) : Prop :=
  ∀ i d t x : ℕ, d < 2^i → x < 2^n → 3^t ≤ 2^n →
    best (i+n) (d+2^i*x) ≤ best i d+t → Gate n t (atX i d x) E

def price (E : ℕ) := 51+1000*toll E

theorem price_ge (E : ℕ) : 1 ≤ price E := by
  have h : 0 ≤ toll E := by unfold toll; positivity
  unfold price
  linarith

theorem compare {n E : ℕ} (h : Return n E) (i d t : ℕ) (hd : d < 2^i) :
    mass (2^n) (fun x => best (i+n) (d+2^i*x) ≤ best i d+t) ≤
      price E * low n t := by
  have hn : 0 ≤ low n t := mass_nonneg ..
  unfold price
  rcases le_or_gt (3^t) (2^n) with ht|ht
  · apply le_trans (b:=mass (2^n) (fun x => Gate n t (atX i d x) E))
      (mass_mono le_rfl (fun x hx => h i d t x hd hx ht))
    linarith only [measure i d n t E,hn]
  apply le_trans (mass_le ..)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  linarith only [easy ht,mul_nonneg (show 0 ≤ toll E by unfold toll; positivity) hn]

lemma scale (K n : ℕ) :
    price (K+2*n) ≤ price (K+2)*(n+1:ℝ)^2 := by
  rw [←sub_nonneg]
  unfold price toll
  push_cast
  ring_nf
  positivity

theorem returns : ∃ K : ℕ, ∀ n : ℕ, Return n (K+2*n) := by
  obtain ⟨K,h⟩ := gates
  refine ⟨K,?_⟩
  intro n i d t x _ _ ht hx
  have hw := h (d+2^i*x) i n t ht
  rw [best_shift] at hw
  exact hw hx

theorem polynomial :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ i n d t : ℕ, d < 2^i →
      mass (2^n) (fun x => best (i+n) (d+2^i*x) ≤ best i d+t) ≤
        K*(n+1:ℝ)^2 * mass (2^n) (fun x => best n x ≤ t) := by
  obtain ⟨K,h⟩ := returns
  exact ⟨price (K+2),price_ge _,fun i n d t hd =>
    (compare (h n) i d t hd).trans (mul_le_mul_of_nonneg_right (scale K n) (mass_nonneg ..))⟩

end Bounds.Rejoin
