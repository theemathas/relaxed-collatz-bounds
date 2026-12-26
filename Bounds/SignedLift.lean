import RelaxedCollatz

/-! Lifting the pinned prescribed-counts criterion to x ↦ 3x+c with a
fixed signed integer constant. Source and target are positive integers.
The proofs work in ℤ so the sign of c needs no truncation convention. -/

namespace Bounds.Signed
open RelaxedCollatz

/-- A finite path through positive integers with the two legal moves.
In particular, a halving is always exact. -/
inductive Path (c : ℤ) : ℤ → ℤ → Prop
  | nil {x} : 0 < x → Path c x x
  | up {x y} : 0 < x → Path c (3*x+c) y → Path c x y
  | down {x y} : Path c x y → Path c (2*x) y

/-- Membership in the orbit under 2 and 3 modulo |c|, for c prime to 6.
Each generator has finite order, so unsigned exponents suffice. -/
def Orbit (c x y : ℤ) : Prop :=
  ∃ a b : ℕ, c ∣ 2^b*y - 3^a*x

variable {c x y : ℤ}

theorem Path.start (p : Path c x y) : 0 < x := by
  induction p <;> omega

theorem Path.orbit (p : Path c x y) : Orbit c x y := by
  induction p with
  | nil => exact ⟨0,0,by simp⟩
  | @up x y _ _ ih =>
    obtain ⟨a,b,t,h⟩ := ih
    refine ⟨a+1,b,t+3^a,?_⟩
    rw [pow_succ]
    linear_combination h
  | @down x y _ ih =>
    obtain ⟨a,b,t,h⟩ := ih
    refine ⟨a,b+1,2*t,?_⟩
    rw [pow_succ]
    linear_combination 2*h

/-- A simultaneous translation at the two endpoints preserves the
legality of all halvings. For nonpositive c, positivity follows backwards
from the target. For positive c it follows forwards from the source. -/
theorem translate {X Y a b : ℕ} {t : ℤ} (p : Runs X a b Y)
    (hx : 0 < x ∨ c ≤ 0) (hy : 0 < y)
    (hX : x = c*X+2^b*t) (hY : y = c*Y+3^a*t) : Path c x y := by
  induction p generalizing x t with
  | nil =>
    simp only [pow_zero,one_mul] at hX hY
    rw [hX,← hY]
    exact .nil hy
  | @up X Y a b p ih =>
    have p' : Path c (3*x+c) y := by
      apply ih (t:=3*t) (by omega)
      · rw [hX]; push_cast; ring
      · rw [hY,pow_succ]; ring
    exact .up (by have := p'.start; omega) p'
  | @down X Y a b p ih =>
    have he : x = 2*(c*X+2^b*t) := by rw [hX,pow_succ]; push_cast; ring
    rw [he]
    exact .down (ih (by omega) rfl hY)

theorem nonzero (hc : c.natAbs.Coprime 6) : c ≠ 0 := by
  rintro rfl
  exact (by decide : ¬Nat.Coprime 0 6) hc

theorem odd (hc : c.natAbs.Coprime 6) : c%2 = 1 := by
  have h := Nat.coprime_two_left.mp (hc.of_dvd_right (by decide : 2 ∣ 6)).symm
  obtain ⟨k,hk⟩ := h
  omega

/-- Extend an existing s-bit solution while preserving its low bits. -/
theorem liftBits (hc : c.natAbs.Coprime 6) {X s b : ℕ} {t : ℤ}
    (hs : x = c*X+2^s*t) (hb : s ≤ b) :
    ∃ X' : ℕ, X ≤ X' ∧ X' ≡ X [MOD 2^s] ∧ ∃ q : ℤ, x = c*X'+2^b*q := by
  induction b, hb using Nat.le_induction with
  | base => exact ⟨X,le_rfl,Nat.ModEq.rfl,t,hs⟩
  | succ b hb ih =>
    obtain ⟨W,hw,hr,u,hu⟩ := ih
    by_cases he : u%2 = 0
    · refine ⟨W,hw,hr,u/2,?_⟩
      rw [pow_succ,mul_assoc,show 2*(u/2) = u by omega]
      exact hu
    have hcu : 2*((u-c)/2) = u-c := by have := odd hc; omega
    refine ⟨W+2^b,hw.trans (Nat.le_add_right _ _),?_,(u-c)/2,?_⟩
    · apply Nat.ModEq.trans _ hr
      have hz := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hb)
      simpa using hz.add_left W
    · rw [pow_succ,mul_assoc,hcu,hu]
      push_cast; ring

theorem quotient (hc : c.natAbs.Coprime 6) {X a b : ℕ} {q : ℤ}
    (hX : x = c*X+2^b*q) (h : c ∣ 2^b*y - 3^a*x) :
    ∃ Y : ℤ, y = c*Y+3^a*q := by
  have hd : c ∣ (2:ℤ)^b*(y-3^a*q) := by
    obtain ⟨v,hv⟩ := h
    refine ⟨v+3^a*X,?_⟩
    rw [hX] at hv
    linear_combination hv
  have dd : c ∣ y-3^a*q := by
    rw [← Int.natAbs_dvd_natAbs] at hd ⊢
    rw [Int.natAbs_mul,Int.natAbs_pow,show (2:ℤ).natAbs = 2 by decide] at hd
    exact ((hc.of_dvd_right (by decide : 2 ∣ 6)).pow_right b).dvd_of_dvd_mul_left hd
  obtain ⟨Y,hY⟩ := dd
  exact ⟨Y,by omega⟩

def normalized (c x y : ℤ) (a b : ℕ) : ℚ :=
  (scale a b*y - 200*x)/c

private theorem normalized_eq {X a b : ℕ} {Y q : ℤ}
    (hc : c ≠ 0) (hX : x = c*X+2^b*q) (hY : y = c*Y+3^a*q) :
    normalized c x y a b = scale a b*Y - 200*X := by
  have hcp : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  unfold normalized scale
  rw [hX,hY]
  push_cast
  field_simp
  ring

theorem windowFacts (X : ℕ) :
    row Certificate.windows (X%128) ≠ [] ∧
    ∀ I ∈ row Certificate.windows (X%128), 100 < I.lo ∧ I.lo < I.hi ∧ I.hi < 500 := by
  have hv := Certificate.verified
  exact windowOK (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1).1 X

/-- Signed criterion from a low-bit congruence and the orbit condition at
the specified pair of exponents. -/
theorem criterion {X a b : ℕ} {t : ℤ} (hc : c.natAbs.Coprime 6)
    (hx : 0 < x) (hy : 0 < y) (hu : ¬3 ∣ y) (hX : 0 < X) (hres : x = c*X+2^7*t)
    (ha : 2 ≤ a) (hb : 7 ≤ b) (hr : 133 ≤ scale a b)
    (ho : c ∣ 2^b*y - 3^a*x)
    (hw : InWindow Certificate.windows X (normalized c x y a b)) : Path c x y := by
  obtain ⟨X',hXX,hm,q,hq⟩ := liftBits hc hres hb
  obtain ⟨Y,hY⟩ := quotient hc hq ho
  rw [normalized_eq (nonzero hc) hq hY] at hw
  obtain ⟨I,hI,hz⟩ := hw
  have hpos : 0 < Y := by
    by_contra! h
    have h' : (Y:ℚ) ≤ 0 := by exact_mod_cast h
    have hlo := ((windowFacts X).2 I hI).1
    have hlo' : (100:ℚ) < I.lo := by exact_mod_cast hlo
    linarith [hz.1, mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ scale a b) h',
      Nat.cast_nonneg (α:=ℚ) X']
  let w := Y.toNat
  have hw : (w:ℤ) = Y := Int.toNat_of_nonneg hpos.le
  rw [← hw] at hY hz
  have hunit : w%3 ≠ 0 := by
    intro h
    have hd : (3:ℤ) ∣ w := by exact_mod_cast Nat.dvd_of_mod_eq_zero h
    apply hu
    rw [hY]
    exact dvd_add (dvd_mul_of_dvd_right hd c)
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  have hp : Runs X' a b w := by
    apply prescribed_counts (hX.trans_le hXX) hunit ha hr
    refine ⟨I,?_,?_⟩
    · rw [show X'%128 = X%128 from hm]
      exact hI
    · unfold coord
      simpa only [Int.cast_natCast] using hz
  exact translate hp (.inl hx) hy hq hY

end Bounds.Signed
