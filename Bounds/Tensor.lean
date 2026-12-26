import Bounds.TensorShift
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp

/-! A weighted tensor obstruction. Lower valuations and upper denominator
weights may be assigned independently at every coordinate. The unique
minimum test uses only the parity at the distinguished monomial. -/

namespace Bounds.Tensor
open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {a b : ι → ℕ} {y : ι → ℤ} {z e : ι → ℚ}
    {p : κ → ι → ℕ} {c : κ → ℤ} {t : κ}
    {X H A d k u v w : ℕ} {x : ℚ}

def weight (a q : ι → ℕ) := ∑ i, a i * q i

private def term (a b : ι → ℕ) (u v : ℕ) (y : ι → ℤ) (q : ι → ℕ) (r : ℤ) :=
  r * (3^(u-weight a q) * ∏ i, y i ^ q i) * 2^(weight b q-v)

private lemma entry {q : ι → ℕ} {r : ℤ}
    (hz : ∀ i, 3^(a i) * z i = (2:ℚ)^(b i) * y i)
    (ha : weight a q ≤ u) (hb : v ≤ weight b q) :
    (3:ℚ)^u * ((r:ℚ)*∏ i, z i ^ q i) =
      (2:ℚ)^v * term a b u v y q r := by
  have he : (3:ℚ)^weight a q * ∏ i, z i^q i =
      (2:ℚ)^weight b q * ∏ i, (y i:ℚ)^q i := by
    unfold weight
    rw [←prod_pow_eq_pow_sum,←prod_pow_eq_pow_sum,←prod_mul_distrib,←prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [pow_mul,pow_mul,←mul_pow,←mul_pow,hz]
  have h₁ : (3:ℚ)^u = 3^(u-weight a q) * 3^(weight a q) := by
    rw [←pow_add,Nat.sub_add_cancel ha]
  have h₂ : (2:ℚ)^weight b q = 2^v * 2^(weight b q-v) := by
    rw [←pow_add,Nat.add_sub_of_le hb]
  rw [h₁,mul_left_comm _ (r:ℚ),mul_assoc ((3:ℚ)^(u-weight a q)),he,h₂]
  unfold term
  push_cast
  ring

/-- Product formula for a homogeneous tensor whose k-th shift derivative
vanishes. The coefficient bound is on the sum of absolute values. -/
theorem vanishing (hd : ∀ t, (∑ i, p t i) = d) (hc : Cancel c p d k)
    (hx : |x| ≤ 2^X) (he : ∀ i, |e i| ≤ 2^H)
    (ha : (∑ t, (c t).natAbs) ≤ 2^A)
    (hz : ∀ i, 3^(a i) * (x+e i) = (2:ℚ)^(b i) * y i)
    (hw : ∀ t, c t ≠ 0 → weight a (p t) ≤ u ∧ v ≤ weight b (p t))
    (hgap : 3^u * 2^(A+d+X*(k-1)+H*d) < 2^v) :
    eval c p (fun i => x+e i) = 0 := by
  let N := ∑ t, term a b u v y (p t) (c t)
  have eq : (3:ℚ)^u * eval c p (fun i => x+e i) = 2^v * N := by
    unfold eval N
    rw [Int.cast_sum,mul_sum,mul_sum]
    apply sum_congr rfl
    intro t _
    by_cases h : c t = 0
    · simp [term,h]
    exact entry hz (hw t h).1 (hw t h).2
  have hu := mul_le_mul_of_nonneg_left (upper hd hc hx he ha) (by positivity : (0:ℚ) ≤ 3^u)
  have h : |(2:ℚ)^v * N| < 2^v := by
    rw [←eq,abs_mul,abs_of_pos (by positivity : (0:ℚ)<3^u)]
    exact hu.trans_lt (by exact_mod_cast hgap)
  have hn : N = 0 := by
    by_contra h'
    rw [abs_mul,abs_of_pos (by positivity : (0:ℚ)<2^v)] at h
    exact h.not_ge (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Int.one_le_abs h'))
  rw [hn,Int.cast_zero,mul_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left (by positivity)

/-- One monomial is isolated on the minimum valuation face, with a
coefficient that survives reduction modulo 2^w. -/
theorem nonzero
    (hz : ∀ i, 3^(a i) * z i = (2:ℚ)^(b i) * y i)
    (ha : ∀ j, c j ≠ 0 → weight a (p j) ≤ u)
    (ht : weight b (p t) = v)
    (hs : ∀ j, j ≠ t → c j ≠ 0 → v+w ≤ weight b (p j))
    (hct : ¬ (2:ℤ)^w ∣ c t)
    (hy : ∀ i, p t i ≠ 0 → IsCoprime 2 (y i)) :
    eval c p z ≠ 0 := by
  classical
  let f (j) := term a b u v y (p j) (c j)
  have eq : (3:ℚ)^u * eval c p z = 2^v * (↑(∑ j, f j):ℚ) := by
    unfold eval
    rw [Int.cast_sum,mul_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases h : c j = 0
    · simp [f,term,h]
    exact entry hz (ha j h) (by
      by_cases h' : j=t
      · exact (h' ▸ ht).ge
      exact (Nat.le_add_right _ _).trans (hs j h' h))
  intro h
  rw [h,mul_zero,eq_comm] at eq
  have he : (∑ j, f j) = 0 := by
    exact_mod_cast (mul_eq_zero.mp eq).resolve_left (by positivity)
  have h₁ : (2:ℤ)^w ∣ ∑ j ∈ univ.erase t, f j := by
    apply dvd_sum
    intro j hj
    by_cases h' : c j = 0
    · simp [f,term,h']
    have := hs j (mem_erase.mp hj).1 h'
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  have h₂ : (2:ℤ)^w ∣ f t := by
    rw [← dvd_add_right h₁,sum_erase_add _ _ (mem_univ t),he]
    exact dvd_zero _
  unfold f term at h₂
  rw [ht,Nat.sub_self,pow_zero,mul_one] at h₂
  have h₃ : IsCoprime (2:ℤ) 3 := ⟨-1,1,by decide⟩
  apply hct
  exact (IsCoprime.mul_right h₃.pow (IsCoprime.prod_right (fun i _ => by
    by_cases h' : p t i = 0
    · rw [h',pow_zero]; exact ⟨0,1,by ring⟩
    exact (hy i h').pow))).dvd_of_dvd_mul_right h₂

theorem obstruction (hd : ∀ t, (∑ i, p t i) = d) (hc : Cancel c p d k)
    (hx : |x| ≤ 2^X) (he : ∀ i, |e i| ≤ 2^H)
    (ha : (∑ t, (c t).natAbs) ≤ 2^A)
    (hz : ∀ i, 3^(a i) * (x+e i) = (2:ℚ)^(b i) * y i)
    (hw : ∀ j, c j ≠ 0 → weight a (p j) ≤ u)
    (ht : weight b (p t) = v)
    (hs : ∀ j, j ≠ t → c j ≠ 0 → v+w ≤ weight b (p j))
    (hct : ¬ (2:ℤ)^w ∣ c t)
    (hy : ∀ i, p t i ≠ 0 → IsCoprime 2 (y i))
    (hgap : 3^u * 2^(A+d+X*(k-1)+H*d) < 2^v) : False := by
  apply nonzero hz hw ht hs hct hy
  apply vanishing hd hc hx he ha hz _ hgap
  intro j hj
  refine ⟨hw j hj,?_⟩
  by_cases h : j=t
  · rw [h,ht]
  exact (Nat.le_add_right _ _).trans (hs j h hj)

#print axioms obstruction

end Bounds.Tensor
