import Bounds.EntropySpace
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-! A rank bound from the growth of a sumset with larger digits.

At each stage choose a nonzero solution of the short relations, and a
coordinate of largest modulus. Separate the digits at this coordinate
by a large stride, and pass to the subspace vanishing there. Previously
enlarged digits do not contribute to pairings with that subspace. -/

namespace Bounds.Entropy
open Finset Module

variable {U : Finset ℕ} {W : ℕ → ℤ} {G Q B R D H k : ℕ}
variable {V : Submodule ℚ (ℕ → ℚ)}

def measure (U : Finset ℕ) (W a : ℕ → ℤ) : ℤ := ∑ i ∈ U, a i * W i

private def pairing (U : Finset ℕ) (x : ℕ → ℚ) (a : ℕ → ℤ) : ℚ :=
  ∑ i ∈ U, (a i : ℚ) * x i

private def digit (a : ℕ → ℤ) (p d i : ℕ) : ℤ := a i + if i = p then d else 0

private lemma digit_bound {a : ℕ → ℤ} (ha : ∀ i ∈ U, (a i).natAbs ≤ B)
    (p : ℕ) (t : Fin Q) (i : ℕ) (hi : i ∈ U) :
    (digit a p (t.val * D) i).natAbs ≤ B + Q * D := by
  have h := ha i hi
  have hd := Nat.mul_le_mul_right D t.isLt.le
  unfold digit
  split <;> omega

private lemma pairing_digit {p : ℕ} (hp : p ∈ U) (d : ℕ) (x : ℕ → ℚ) (a : ℕ → ℤ) :
    pairing U x (digit a p d) = pairing U x a + d * x p := by
  unfold pairing digit
  push_cast
  simp [add_mul, ite_mul, sum_add_distrib, hp]

private lemma measure_digit {p : ℕ} (hp : p ∈ U) (d : ℕ) (a : ℕ → ℤ) :
    measure U W (digit a p d) = measure U W a + d * W p := by
  simp [measure, digit, add_mul, ite_mul, sum_add_distrib, hp]

private lemma pairing_eq {a b : ℕ → ℤ} {x : ℕ → ℚ}
    (hx : x ∈ S U W G)
    (ha : ∀ i ∈ U, (a i).natAbs ≤ B) (hb : ∀ i ∈ U, (b i).natAbs ≤ B)
    (hB : 2 * B ≤ 2^G) (he : measure U W a = measure U W b) :
    pairing U x a = pairing U x b := by
  have h := (mem_S.mp hx).2 (fun i => a i - b i) (by
    intro i hi
    change (a i - b i).natAbs ≤ _
    have h₁ := ha i hi
    have h₂ := hb i hi
    omega) (by
      simp only [sub_mul, sum_sub_distrib]
      exact sub_eq_zero.mpr he)
  simp only [Int.cast_sub, sub_mul, sum_sub_distrib] at h
  exact sub_eq_zero.mp h

private lemma large_digit {u v X : ℚ} {t t' : ℕ}
    (hu : |u| ≤ R * |X|) (hv : |v| ≤ R * |X|) (hX : 0 < |X|)
    (hD : 2 * R < D) (he : u + (↑(t * D) : ℚ) * X = v + (↑(t' * D) : ℚ) * X) :
    t = t' := by
  have h₁ : |v-u| ≤ 2 * R * |X| := by
    exact (abs_sub v u).trans (by linarith)
  have h₂ : v - u = ((t:ℚ)-t') * D * X := by
    push_cast at he
    linarith
  by_contra hne
  have h₃ : (1 : ℚ) ≤ |(t:ℚ)-t'| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have ht : (t:ℚ) + 1 ≤ t' := by exact_mod_cast h
      exact (le_trans (by linarith : (1:ℚ) ≤ -((t:ℚ) - t')) (neg_le_abs _))
    · have ht : (t':ℚ) + 1 ≤ t := by exact_mod_cast h
      exact (le_trans (by linarith : (1:ℚ) ≤ ((t:ℚ) - t')) (le_abs_self _))
  rw [h₂, abs_mul, abs_mul, abs_of_nonneg (show (0:ℚ) ≤ D from Nat.cast_nonneg D)] at h₁
  have h₄ := le_of_mul_le_mul_right h₁ hX
  have h₅ : (2:ℚ) * R < D := by exact_mod_cast hD
  exact (not_le_of_gt h₅) ((le_mul_of_one_le_left (Nat.cast_nonneg D) h₃).trans h₄)

private lemma pivot [FiniteDimensional ℚ V] (hV : V ≤ S U W G) (hv : 1 ≤ finrank ℚ V) :
    ∃ x ∈ V, ∃ p ∈ U, 0 < |x p| ∧ ∀ i ∈ U, |x i| ≤ |x p| := by
  obtain ⟨x, hx, hne⟩ := V.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp hv)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hi' : i ∈ U := by
    by_contra h
    exact hi ((mem_S.mp (hV hx)).1 i h)
  obtain ⟨p, hp, hm⟩ := exists_max_image U (fun j => |x j|) ⟨i, hi'⟩
  exact ⟨x, hx, p, hp, (abs_pos.mpr hi).trans_le (hm _ hi'), hm⟩

private lemma vanish [FiniteDimensional ℚ V] (p : ℕ) :
    ∃ V' : Submodule ℚ (ℕ → ℚ), V' ≤ V ∧ (∀ x ∈ V', x p = 0) ∧
      finrank ℚ V ≤ finrank ℚ V' + 1 := by
  let e : V →ₗ[ℚ] ℚ := (LinearMap.proj p).comp V.subtype
  let m := V.subtype.comp (LinearMap.ker e).subtype
  refine ⟨LinearMap.range m, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    exact y.val.property
  · intro x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    exact y.property
  · have hm : Function.Injective m :=
      V.injective_subtype.comp (LinearMap.ker e).injective_subtype
    rw [LinearMap.finrank_range_of_inj hm]
    have h := e.finrank_range_add_finrank_ker
    have he := (LinearMap.range e).finrank_le
    rw [finrank_self] at he
    omega

private lemma measure_bound {a : ℕ → ℤ} (ha : ∀ i ∈ U, (a i).natAbs ≤ B)
    (hW : ∀ i ∈ U, (W i).natAbs ≤ H) :
    (measure U W a).natAbs ≤ U.card * (B * H) := by
  have h : |measure U W a| ≤ ∑ _i ∈ U, (↑(B * H) : ℤ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    rw [← Int.natCast_natAbs, Int.natAbs_mul]
    exact_mod_cast Nat.mul_le_mul (ha _ hi) (hW _ hi)
  rw [sum_const, nsmul_eq_mul, ← Int.natCast_natAbs] at h
  exact_mod_cast h

private lemma measure_card {α : Type} [Fintype α] {f : α → ℕ → ℤ}
    (ha : ∀ a i, i ∈ U → (f a i).natAbs ≤ B)
    (hW : ∀ i ∈ U, (W i).natAbs ≤ H) (hi : Function.Injective fun a => measure U W (f a)) :
    Fintype.card α ≤ 2 * (U.card * (B * H)) + 1 := by
  let C := U.card * (B * H)
  let I := Icc (-(C:ℤ)) (C:ℤ)
  have h : Fintype.card α ≤ I.card := by
    rw [← card_univ]
    apply card_le_card_of_injOn (fun a => measure U W (f a)) _ hi.injOn
    intro a _
    change measure U W (f a) ∈ Icc (-(C:ℤ)) (C:ℤ)
    apply mem_Icc.mpr
    have hb : (measure U W (f a)).natAbs ≤ C := measure_bound (ha a) hW
    omega
  unfold I at h
  rw [Int.card_Icc] at h
  change Fintype.card α ≤ 2 * C + 1
  omega

private lemma expansion {α : Type} [Fintype α] [FiniteDimensional ℚ V] (hV : V ≤ S U W G)
    (hk : k ≤ finrank ℚ V) {f : α → ℕ → ℤ}
    (ha : ∀ a i, i ∈ U → (f a i).natAbs ≤ B)
    (hW : ∀ i ∈ U, (W i).natAbs ≤ H) (hi : Function.Injective fun a => measure U W (f a))
    (hr : ∀ x ∈ V, ∀ p ∈ U, (∀ i ∈ U, |x i| ≤ |x p|) →
      ∀ a, |pairing U x (f a)| ≤ R * |x p|)
    (hD : 2 * R < D) (hG : 2 * (B + k * (Q * D)) ≤ 2^G) :
    Fintype.card α * Q^k ≤ 2 * (U.card * ((B + k * (Q * D)) * H)) + 1 := by
  induction k generalizing α V B with
  | zero =>
    simpa using measure_card ha hW hi
  | succ k ih =>
    obtain ⟨x,hx,p,hp,hx',hm⟩ := pivot hV (by omega)
    obtain ⟨V',hle,hvan,hk'⟩ := vanish (V := V) p
    letI := Submodule.finiteDimensional_of_le hle
    let g : α × Fin Q → ℕ → ℤ := fun a => digit (f a.1) p (a.2.val * D)
    have ha' : ∀ a i, i ∈ U → (g a i).natAbs ≤ B + Q * D :=
      fun a => digit_bound (ha a.1) p a.2
    rw [Nat.succ_mul k, add_comm (k * _), ← add_assoc B] at hG ⊢
    have hi' : Function.Injective fun a => measure U W (g a) := by
      rintro ⟨a,t⟩ ⟨b,t'⟩ he
      have h := pairing_eq (hV hx) (ha' (a,t)) (ha' (b,t')) (by omega) he
      change pairing U x (digit (f a) p (t.val * D)) =
        pairing U x (digit (f b) p (t'.val * D)) at h
      rw [pairing_digit hp, pairing_digit hp] at h
      have ht : t = t' := Fin.ext <| large_digit (hr x hx p hp hm a) (hr x hx p hp hm b) hx' hD h
      subst t'
      change measure U W (digit (f a) p (t.val * D)) =
        measure U W (digit (f b) p (t.val * D)) at he
      rw [measure_digit hp, measure_digit hp] at he
      exact Prod.ext (hi (add_right_cancel he)) rfl
    have hr' : ∀ y ∈ V', ∀ u ∈ U, (∀ i ∈ U, |y i| ≤ |y u|) →
        ∀ a, |pairing U y (g a)| ≤ R * |y u| := by
      intro y hy u hu hum a
      have h := hr y (hle hy) u hu hum a.1
      unfold g
      simpa only [pairing_digit hp, hvan y hy, mul_zero, add_zero] using h
    have ht := ih (hle.trans hV) (by omega) ha' hi' hr' hG
    rw [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_succ'] at ht
    exact ht

/-- A set of bounded digit words whose integer sums are all different
must leave room for `Q` additional choices per dimension of `S`. -/
theorem measure_expansion {α : Type} [Fintype α] {f : α → ℕ → ℤ}
    (ha : ∀ a i, i ∈ U → (f a i).natAbs ≤ B)
    (hW : ∀ i ∈ U, (W i).natAbs ≤ H)
    (hD : 2 * (U.card * B) < D)
    (hG : 2 * (B + U.card * (Q * D)) ≤ 2^G) :
    (univ.image fun a => measure U W (f a)).card * Q ^ finrank ℚ (S U W G) ≤
      2 * (U.card * ((B + U.card * (Q * D)) * H)) + 1 := by
  let A := univ.image fun a => measure U W (f a)
  have hrep (u : A) : ∃ a, measure U W (f a) = u.val := by
    obtain ⟨a, _, he⟩ := mem_image.mp u.property
    exact ⟨a, he⟩
  choose rep hrep using hrep
  let g : A → ℕ → ℤ := fun u => f (rep u)
  have hi : Function.Injective fun u => measure U W (g u) := by
    intro u v he
    exact Subtype.ext ((hrep u).symm.trans (he.trans (hrep v)))
  have hr : ∀ x ∈ S U W G, ∀ p ∈ U, (∀ i ∈ U, |x i| ≤ |x p|) →
      ∀ u, |pairing U x (g u)| ≤ (U.card * B : ℕ) * |x p| := by
    intro x _ p _ hm u
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i ∈ U, B * |x p| := by
        apply sum_le_sum
        intro i hi
        rw [abs_mul, ← Int.cast_abs, ← Nat.cast_natAbs]
        exact mul_le_mul (by exact_mod_cast ha (rep u) i hi) (hm i hi)
          (abs_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  have hle : B + finrank ℚ (S U W G) * (Q * D) ≤ B + U.card * (Q * D) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ finrank_S_le) B
  have h := expansion (V := S U W G) le_rfl le_rfl (fun u => ha (rep u)) hW hi hr hD
    ((Nat.mul_le_mul_left 2 hle).trans hG)
  rw [Fintype.card_coe] at h
  exact h.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right H hle))) 1)

end Bounds.Entropy
