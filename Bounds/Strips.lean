import Bounds.Replace
import Bounds.Tree

/-! Exact planar coverage for the replacement rule. A residue leaf carries
a dictionary of strips and a chain of indices for each phase interval. -/

namespace Bounds
open RelaxedCollatz

/-- Main counts and shift, a prefix and offset interval, then a suffix
and its final magnitude. -/
structure Witness where
  a : ℕ
  b : ℕ
  m : ℕ
  f : Front
  l : ℕ
  h : ℕ
  p : ℕ
  q : ℕ
  c : ℕ
  v : ℕ

/-- Precompute the affine boundaries and thresholds once per witness. -/
structure Region where
  L : ℚ
  H : ℚ
  slope : ℚ
  start : ℚ
  gain : ℚ
  retry : Bool

def Witness.valid (k u : ℕ) (w : Witness) : Bool :=
  1 ≤ w.a && w.a ≤ 24 && w.b ≤ 19 && w.m%3 != 0 &&
  w.f.check k u 11 7 w.f.start (w.f.limit w.l) (w.f.limit w.h) &&
  w.p ≤ 10 && w.b+w.q ≤ 19 && word w.p w.q w.c &&
  3^w.p*w.m == 2^w.q*w.v + w.c

def Witness.region (w : Witness) : Region :=
  let z := ratio w.a w.b
  ⟨w.f.limit w.l,w.f.limit w.h,z*w.m,max w.f.start (151/1000) / z,
    z*ratio w.p w.q,w.m == 1⟩

def Region.lo (r : Region) (t : ℚ) := r.L + r.slope*t
def Region.hi (r : Region) (t : ℚ) := r.H + r.slope*t

/-- A full gain works through d=8. Otherwise retrying from -1 is valid
only for d at most 5/2. Test the gain at the left phase endpoint. -/
def Region.cap (r : Region) (l : ℚ) : ℚ :=
  if 1001/1000 ≤ l*r.gain then 8 else 5/2

def Region.usable (r : Region) (l : ℚ) : Bool :=
  r.start ≤ l && (1001/1000 ≤ l*r.gain || r.retry)

def Region.Sound (k u : ℕ) (r : Region) : Prop :=
  ∀ l t d : ℚ, l ≤ t → r.usable l = true →
  r.lo t ≤ d → d ≤ r.hi t → d ≤ r.cap l → Choice k u t d

theorem Witness.sound {w : Witness} {k u : ℕ} (h : w.valid k u = true) :
    Region.Sound k u w.region := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha,ha'⟩,hb⟩,hm⟩,hf⟩,hp⟩,hq⟩,hw⟩,he⟩ := h
  intro l t d ht hu hL hH hcap
  simp only [Region.usable,region,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq] at hu
  simp only [Region.lo,Region.hi,Region.cap,region] at hL hH hcap
  have hz := ratio_pos w.a w.b
  have hg := mul_pos hz (ratio_pos w.p w.q)
  have hR := (div_le_iff₀ hz).mp (hu.1.trans ht)
  obtain ⟨hstart,hmin⟩ := max_le_iff.mp hR
  refine ⟨w.a,w.b,w.m,ha,ha',hb,hm,Front.check_sound hf hstart ?_ ?_,?_⟩
  · linarith
  · linarith
  · by_cases hs : 1001/1000 ≤ l*(ratio w.a w.b * ratio w.p w.q)
    · right
      refine ⟨w.p,w.q,w.c,w.v,hp,hq,hw,he,?_⟩
      rw [mul_assoc]
      exact hs.trans (mul_le_mul_of_nonneg_right ht hg.le)
    · rw [if_neg hs] at hcap
      exact .inl ⟨hu.2.resolve_left hs,hcap,hmin⟩

end Bounds
