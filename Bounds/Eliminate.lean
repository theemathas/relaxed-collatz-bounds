import Bounds.Block
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Integer elimination on a family of simultaneous congruences.

Only the number of columns enters the loss. The number of rows can be
arbitrarily large. No independence of the columns is assumed. -/
namespace Bounds.Compression
open Finset

variable {ι : Type}

def loss : ℕ → ℕ
  | 0 => 0
  | n+1 => 3 * loss n + 5

theorem two_mono {m n : ℕ} (h : m ≤ n) : (2:ℚ)^m ≤ 2^n :=
  pow_le_pow_right₀ (by decide) h

theorem two_strict {m n : ℕ} (h : m < n) : (2:ℚ)^m < 2^n :=
  pow_lt_pow_right₀ (by decide) h

theorem two_self (n : ℕ) : (n:ℚ) ≤ 2^n := by
  exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le

theorem mul_bound {x y : ℚ} {a b : ℕ} (hx : |x| ≤ 2^a) (hy : |y| ≤ 2^b) :
    |x*y| ≤ 2^(a+b) := by
  rw [abs_mul, pow_add]
  exact mul_le_mul hx hy (abs_nonneg _) (by positivity)

theorem sub_bound {x y : ℚ} {a : ℕ} (hx : |x| ≤ 2^a) (hy : |y| ≤ 2^a) :
    |x-y| ≤ 2^(a+1) := by
  rw [pow_succ]
  exact (abs_sub x y).trans (by linarith)

theorem dot_bound (s : Finset ι) {c u : ι → ℚ} {v w X : ℕ}
    (hs : (s.card:ℚ) ≤ 2^v)
    (hc : ∀ j ∈ s, |c j| ≤ 2^X) (hu : ∀ j ∈ s, |u j| ≤ 2^w) :
    |∑ j ∈ s, c j * u j| ≤ 2^(v+(X+w)) := by
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_card_nsmul _ _ (2^(X+w) : ℚ)
    (fun j hj => mul_bound (hc j hj) (hu j hj))).trans
  rw [nsmul_eq_mul, pow_add 2 v]
  exact mul_le_mul_of_nonneg_right hs (by positivity)

theorem abs_ge_one {u : ℤ} (h : u ≠ 0) : 1 ≤ |(u:ℚ)| := by
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast Int.natAbs_pos.mpr h

/-- A rational error with only a power of three in the denominator. -/
def Vanishes (A P : ℕ) (x : ℚ) : Prop :=
  ∃ e : ℤ, (3:ℚ)^A * x = 2^P * e

theorem vanish_zero (A P : ℕ) : Vanishes A P 0 := ⟨0, by simp⟩

theorem Vanishes.elim {A P : ℕ} {z : ℤ}
    (h : Vanishes A P z) (hz : |(z:ℚ)| < 2^P) : z = 0 := by
  obtain ⟨e,he⟩ := h
  have hd : (2:ℤ)^P ∣ 3^A * z := ⟨e,by exact_mod_cast he⟩
  have hn : 2^P ∣ 3^A * z.natAbs := by
    have h' := Int.natAbs_dvd_natAbs.mpr hd
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h'
  have hp := (((show Nat.Coprime 2 3 by decide).pow_left P).pow_right A).dvd_of_dvd_mul_left hn
  rw [← Int.cast_abs, ← Nat.cast_natAbs] at hz
  have hz' : z.natAbs < 2^P := by exact_mod_cast hz
  by_contra hne
  exact hz'.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hp)

theorem Vanishes.cross {A P : ℕ} {x y : ℚ}
    (hx : Vanishes A P x) (hy : Vanishes A P y) (u v : ℤ) :
    Vanishes A P (u*x - v*y) := by
  obtain ⟨e,he⟩ := hx
  obtain ⟨f,hf⟩ := hy
  refine ⟨u*e-v*f,?_⟩
  push_cast
  linear_combination (u:ℚ)*he - (v:ℚ)*hf

/-- A uniform coefficient bound after eliminating one pivot. -/
theorem pivot_bound {s : Finset ι} {z p : ℤ} {u : ι → ℤ} {c : ι → ℚ}
    {X Y w : ℕ} (hXY : X ≤ Y) (hw : 0 < w) (hs : (s.card:ℚ) ≤ 2^w)
    (hp : p ≠ 0) (hz : |(z:ℚ)| ≤ 2^X) (hu : ∀ j ∈ s, |(u j:ℚ)| ≤ 2^w)
    (hc : ∀ j ∈ s, |c j| ≤ 2^Y) :
    |((z:ℚ) - ∑ j ∈ s, c j * (u j:ℚ)) / p| ≤ 2^(Y+3*w) := by
  rw [abs_div]
  have hp' := abs_ge_one hp
  apply (div_le_iff₀ (by linarith : 0 < |(p:ℚ)|)).mpr
  apply le_trans _ (le_mul_of_one_le_right (by positivity) hp')
  exact (sub_bound (hz.trans (two_mono (show X ≤ w+(Y+w) by omega)))
    (dot_bound s hs hc hu)).trans (two_mono (by omega))

theorem cross_dot (s : Finset ι) (c : ι → ℚ) (u v : ι → ℤ) (p q : ℤ) :
    (∑ j ∈ s, c j * ((p*u j-q*v j:ℤ):ℚ)) =
      p * (∑ j ∈ s, c j * (u j:ℚ)) - q * (∑ j ∈ s, c j * (v j:ℚ)) := by
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  push_cast
  ring

theorem cross_bound {z y p q : ℤ} {X w : ℕ}
    (hz : |(z:ℚ)| ≤ 2^X) (hy : |(y:ℚ)| ≤ 2^X)
    (hp : |(p:ℚ)| ≤ 2^w) (hq : |(q:ℚ)| ≤ 2^w) (hw : 0 < w) :
    |((p*z-q*y:ℤ):ℚ)| ≤ 2^(X+2*w) := by
  push_cast
  exact (sub_bound (mul_bound hp hz) (mul_bound hq hy)).trans (two_mono (by omega))

variable [DecidableEq ι]

theorem insert_dot (i : ι) (s : Finset ι) (hi : i ∉ s)
    (v : ℚ) (b u : ι → ℚ) :
    (∑ j ∈ insert i s, Function.update b i v j * u j) =
      v*u i + ∑ j ∈ s, b j * u j := by
  rw [sum_insert hi,Function.update_self]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]

/-- Congruences with short integer columns give a single **exact**
rational linear combination on all rows. We also get a short
representation when the original representation was exact. -/
theorem eliminate (s : Finset ι) (rows : Finset ℕ)
    (A P X w : ℕ) (z : ℕ → ℤ) (u : ℕ → ι → ℤ)
    (hw : 0 < w) (hs : (s.card:ℚ) ≤ 2^w)
    (hz : ∀ r ∈ rows, |(z r:ℚ)| ≤ 2^X)
    (hu : ∀ r ∈ rows, ∀ j ∈ s, |(u r j:ℚ)| ≤ 2^w)
    (hP : X + loss s.card*w < P) (a : ι → ℚ)
    (ha : ∀ r ∈ rows, Vanishes A P (z r - ∑ j ∈ s, a j * (u r j:ℚ))) :
    ∃ b : ι → ℚ,
      (∀ r ∈ rows, (z r:ℚ) = ∑ j ∈ s, b j * (u r j:ℚ)) ∧
      (∀ j ∈ s, |b j| ≤ 2^(X + loss s.card*w)) := by
  induction s using Finset.induction_on generalizing X w z u with
  | empty =>
    refine ⟨fun _ => 0,?_,by simp⟩
    intro r hr
    have hh := ha r hr
    simp only [sum_empty,sub_zero] at hh
    rw [hh.elim ((hz r hr).trans_lt (two_strict (by omega)))]
    simp
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,loss] at hP ⊢
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one] at hs
    have hs' : (s.card:ℚ) ≤ 2^w := by linarith
    have ui : ∀ r ∈ rows, |(u r i:ℚ)| ≤ 2^w :=
      fun r hr => hu r hr i (mem_insert_self ..)
    have us : ∀ r ∈ rows, ∀ j ∈ s, |(u r j:ℚ)| ≤ 2^w :=
      fun r hr j hj => hu r hr j (mem_insert_of_mem hj)
    have hex : X + (3*loss s.card+5)*w =
        X+2*w + loss s.card*(3*w) + 3*w := by ring
    rw [hex] at hP ⊢
    by_cases pivot : ∃ t ∈ rows, u t i ≠ 0
    · obtain ⟨t,ht,hne⟩ := pivot
      let Z := fun r => u t i*z r - u r i*z t
      let U := fun r j => u t i*u r j - u r i*u t j
      have hZ : ∀ r ∈ rows, |(Z r:ℚ)| ≤ 2^(X+2*w) :=
        fun r hr => cross_bound (hz r hr) (hz t ht) (ui t ht) (ui r hr) hw
      have hU : ∀ r ∈ rows, ∀ j ∈ s, |(U r j:ℚ)| ≤ 2^(3*w) := by
        intro r hr j hj
        rw [show 3*w = w+2*w by omega]
        exact cross_bound (us r hr j hj) (us t ht j hj) (ui t ht) (ui r hr) hw
      have hcong : ∀ r ∈ rows, Vanishes A P (Z r - ∑ j ∈ s, a j * (U r j:ℚ)) := by
        intro r hr
        have e := (ha r hr).cross (ha t ht) (u t i) (u r i)
        simp only [sum_insert hi] at e
        unfold Z U
        rw [cross_dot]
        push_cast
        convert e using 1
        ring
      obtain ⟨b,hb,hc⟩ := ih (X+2*w) (3*w) Z U (by omega)
        (hs'.trans (two_mono (by omega))) hZ hU (by omega) hcong
      let v := ((z t:ℚ) - ∑ j ∈ s, b j * (u t j:ℚ)) / u t i
      refine ⟨Function.update b i v,?_,?_⟩
      · intro r hr
        have h := hb r hr
        unfold Z U at h
        rw [cross_dot] at h
        push_cast at h
        rw [insert_dot i s hi]
        have hp : (u t i:ℚ) ≠ 0 := by exact_mod_cast hne
        unfold v
        field_simp
        linarith
      · intro j hmem
        rcases mem_insert.mp hmem with rfl|hj
        · rw [Function.update_self]
          exact pivot_bound (by omega) hw hs' hne (hz t ht) (us t ht) hc
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]
        exact (hc j hj).trans (two_mono (by omega))
    · push Not at pivot
      have hcong : ∀ r ∈ rows, Vanishes A P (z r - ∑ j ∈ s, a j * (u r j:ℚ)) := by
        intro r hr
        simpa only [sum_insert hi,pivot r hr,Int.cast_zero,mul_zero,zero_add] using ha r hr
      have ex : loss s.card * (3*w) = 3*(loss s.card*w) := by ring
      obtain ⟨b,hb,hc⟩ := ih X w z u hw hs' hz us (by omega) hcong
      refine ⟨Function.update b i 0,?_,?_⟩
      · intro r hr
        rw [insert_dot i s hi,zero_mul,zero_add]
        exact hb r hr
      · intro j hmem
        rcases mem_insert.mp hmem with rfl|hj
        · rw [Function.update_self,abs_zero]
          positivity
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]
        exact (hc j hj).trans (two_mono (by omega))

end Bounds.Compression
