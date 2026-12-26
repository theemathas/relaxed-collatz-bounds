import Bounds.Block
import Bounds.LadderSelect
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Clearing separated sparse sums

At an index b whose G-neighborhood contains no exponent, truncate
the sparse sum immediately before b. After multiplication by 3^q,
the retained side has no denominator. On the other side all powers
of two have at least b+G bits. This gives exact divisibility.
-/

namespace Bounds.Ladder
open Finset RelaxedCollatz

private def Whole (x : ℚ) : Prop := ∃ z : ℤ, x = z

private theorem Whole.add {x y : ℚ} (hx : Whole x) (hy : Whole y) : Whole (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,by simp⟩

private theorem Whole.sub {x y : ℚ} (hx : Whole x) (hy : Whole y) : Whole (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,by simp⟩

private theorem whole_sum {ι : Type} {s : Finset ι} {f : ι → ℚ}
    (h : ∀ i ∈ s, Whole (f i)) : Whole (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

private theorem whole_coprime {x : ℚ} {a b : ℕ}
    (h₂ : Whole (2^a*x)) (h₃ : Whole (3^b*x)) : Whole x := by
  have h : IsCoprime (2:ℤ) 3 := ⟨-1,1,by norm_num⟩
  obtain ⟨u,v,he⟩ := h.pow (m := a) (n := b)
  have he' : (u:ℚ)*2^a+v*3^b = 1 := by exact_mod_cast he
  obtain ⟨A,hA⟩ := h₂
  obtain ⟨B,hB⟩ := h₃
  refine ⟨u*A+v*B, ?_⟩
  push_cast
  rw [← hA, ← hB, ← mul_assoc, ← mul_assoc, ← add_mul, he', one_mul]

private theorem whole_term {a b q d : ℕ} (ha : a ≤ q) (hb : d ≤ b) (z : ℤ) :
    Whole ((3:ℚ)^q / 2^d * (z * ratio a b)) := by
  refine ⟨3^(q-a) * 2^(b-d) * z, ?_⟩
  push_cast
  unfold ratio
  have h₃ : (3:ℚ)^q = 3^a * 3^(q-a) := by rw [← pow_add, Nat.add_sub_of_le ha]
  have h₂ : (2:ℚ)^b = 2^d * 2^(b-d) := by rw [← pow_add, Nat.add_sub_of_le hb]
  rw [h₃,h₂]
  field_simp

/-- The sum of all terms whose power-of-two exponent is at least
G below the sample position. -/
def early {J : ℕ} (c : Fin J → ℤ) (i j : Fin J → ℕ) (G b : ℕ) : ℚ :=
  ∑ t ∈ univ.filter (fun t => j t + G ≤ b), (c t:ℚ) * ratio (i t) (j t)

private theorem whole_early {J q G b : ℕ} {i j : Fin J → ℕ} (c : Fin J → ℤ) (D x : ℕ)
    (h : ∀ t, j t + G ≤ b → i t ≤ q) :
    Whole (3^q * ((D:ℚ)*x + early c i j G b)) := by
  rw [mul_add]
  apply Whole.add
  · exact ⟨3^q * ((D:ℤ)*x), by push_cast; ring⟩
  unfold early
  rw [mul_sum]
  apply whole_sum
  intro t ht
  simpa using whole_term (h t (mem_filter.mp ht).2) (Nat.zero_le (j t)) (c t)

theorem divisible {J a B D x y q b G N : ℕ} {c : Fin J → ℤ} {i j : Fin J → ℕ}
    (he : (D:ℚ)*x + ∑ t, (c t:ℚ)*ratio (i t) (j t) = D * ratio a B * y)
    (hbig : ∀ t, i t ≤ N) (hB : b+G ≤ B) (hs : Separated G j b)
    (hq : ∀ t, j t + G ≤ b → i t ≤ q) :
    ∃ z : ℤ, (3:ℚ)^q / 2^b * (D*x + early c i j G b) = 2^G * z := by
  let X := (D:ℚ)*x + early c i j G b
  let Z := (3:ℚ)^q / 2^(b+G) * X
  have h₂ : Whole (2^(b+G)*Z) := by
    rw [show 2^(b+G)*Z = 3^q*X by unfold Z; field_simp]
    exact whole_early c D x hq
  have h₃ : Whole (3^(a+N)*Z) := by
    let S := univ.filter (fun t => ¬ j t + G ≤ b)
    have hX : X = (D*y:ℤ)*ratio a B - ∑ t ∈ S, (c t:ℚ)*ratio (i t) (j t) := by
      rw [eq_sub_iff_add_eq]
      unfold X early S
      rw [add_assoc,sum_filter_add_sum_filter_not,he]
      push_cast
      ring
    rw [show 3^(a+N)*Z = (3:ℚ)^(a+N+q)/2^(b+G) * X by unfold Z; rw [pow_add (3:ℚ) (a+N) q]; ring]
    rw [hX,mul_sub,mul_sum]
    apply Whole.sub
    · exact whole_term (by omega) hB _
    apply whole_sum
    intro t ht
    have hge : b+G ≤ j t := (hs t).resolve_left (mem_filter.mp ht).2
    exact whole_term ((hbig t).trans (by omega)) hge _
  obtain ⟨z,hz⟩ := whole_coprime h₂ h₃
  refine ⟨z,?_⟩
  rw [← hz]
  change (3:ℚ)^q / 2^b * X = _
  unfold Z
  rw [pow_add]
  field_simp

end Bounds.Ladder
