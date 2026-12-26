import Bounds.Rules

/-! A common finite prefix check for the lifted loops, starts and replacements.
It feeds the *actual positive integers* to the pinned reachability criterion. -/

namespace Bounds
open RelaxedCollatz

structure Front where
  p : ℕ
  q : ℕ
  c : ℕ
  deriving Repr

def Front.out (f : Front) (x : ℕ) := (3^f.p*x+f.c)/2^f.q

def Front.valid (f : Front) (k u : ℕ) : Bool :=
  f.q + 7 ≤ k && word f.p f.q f.c &&
    (3^f.p*u+f.c) % 2^f.q == 0

def Front.bands (f : Front) (u : ℕ) := row Certificate.windows (f.out u % 128)

def Front.start (f : Front) := (133/200:ℚ) * ratio f.p f.q

def Front.limit (f : Front) (l : ℕ) : ℚ :=
  (f.c:ℚ)/3^f.p + ratio f.p f.q * (l/200)

/-- One prefix and one window interval witness the sufficient criterion.
The budgets A and B bound the prefix counts, leaving two up steps for
the criterion. -/
def Accept (k u A B : ℕ) (R C : ℚ) : Prop :=
  ∃ f : Front, f.valid k u = true ∧ f.p ≤ A ∧ f.q ≤ B ∧ f.start ≤ R ∧
    ∃ I ∈ f.bands u, f.limit I.lo ≤ C ∧ C ≤ f.limit I.hi

theorem Front.sound {f : Front} {k u x : ℕ} (hf : f.valid k u = true)
    (hx : x % 2^k = u) :
    Runs x f.p f.q (f.out x) ∧ 3^f.p*x + f.c = 2^f.q*f.out x ∧
      f.out x % 128 = f.out u % 128 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hf
  obtain ⟨⟨hk,hw⟩,hc⟩ := hf
  have hx' : x ≡ u [MOD 2^k] := hx ▸ (Nat.mod_modEq x (2^k)).symm
  have hs := (hx'.mul_left (3^f.p)).add_right f.c
  have hd : 2^f.q ∣ 3^f.p*u+f.c := Nat.dvd_of_mod_eq_zero hc
  have hd' := (hs.dvd_iff (pow_dvd_pow 2 (by omega : f.q ≤ k))).mpr hd
  have he : 2^f.q*f.out x = 3^f.p*x+f.c := Nat.mul_div_cancel' hd'
  have hu : 2^f.q*f.out u = 3^f.p*u+f.c := Nat.mul_div_cancel' hd
  refine ⟨word_sound hw he.symm,he.symm,?_⟩
  change f.out x ≡ f.out u [MOD 2^7]
  apply Nat.ModEq.mul_left_cancel' (by positivity : 2^f.q ≠ 0)
  rw [he,hu,← pow_add]
  exact hs.of_dvd (pow_dvd_pow 2 hk)

theorem Accept.sound {k u A B x y a b : ℕ} {C : ℚ}
    (ha : A+2 ≤ a) (hb : B ≤ b)
    (hx : 0 < x) (hr : x % 2^k = u) (hy : y%3 ≠ 0)
    (he : C = ratio a b * y - x) (h : Accept k u A B (ratio a b) C) :
    Runs x a b y := by
  obtain ⟨f,hf,hp,hq,hs,I,hI,hL,hH⟩ := h
  obtain ⟨p,hx',hmod⟩ := f.sound hf hr
  have hpos := Within.pos (n:=f.p+f.q) (x:=x) (y:=f.out x) ⟨_,_,p,le_rfl⟩ hx
  have hpr := ratio_pos f.p f.q
  have hrat : ratio a b = ratio f.p f.q * ratio (a-f.p) (b-f.q) := by
    rw [← ratio_append,Nat.add_sub_of_le (by omega),Nat.add_sub_of_le (by omega)]
  have hxq : (3:ℚ)^f.p*x + f.c = 2^f.q*f.out x := by exact_mod_cast hx'
  have hoff : C = (f.c:ℚ)/3^f.p +
      ratio f.p f.q * (ratio (a-f.p) (b-f.q) * y - f.out x) := by
    rw [he,hrat]
    have hbase : (f.c:ℚ)/3^f.p - ratio f.p f.q * f.out x = -(x:ℚ) := by
      unfold ratio
      field_simp
      linarith
    linarith
  have hscale : 133 ≤ scale (a-f.p) (b-f.q) := by
    rw [← Paper.rescale]
    unfold Front.start at hs
    rw [hrat,mul_comm] at hs
    linarith [le_of_mul_le_mul_left hs hpr]
  have hwin : InWindow Certificate.windows (f.out x)
      (coord (f.out x) y (scale (a-f.p) (b-f.q))) := by
    refine ⟨I,?_,?_⟩
    · rw [hmod]
      exact hI
    · rw [← Paper.rescale]
      unfold Front.limit at hL hH
      rw [hoff,add_le_add_iff_left] at hL hH
      have hl := le_of_mul_le_mul_left hL hpr
      have hh := le_of_mul_le_mul_left hH hpr
      unfold coord
      constructor <;> linarith
  have result := p.append (prescribed_counts hpos hy (by omega) hscale hwin)
  rwa [Nat.add_sub_of_le (by omega : f.p ≤ a), Nat.add_sub_of_le (by omega : f.q ≤ b)] at result

/-- A single interval test for all ratios at least R and offsets in [L,H]. -/
def Front.check (f : Front) (k u A B : ℕ) (R L H : ℚ) : Bool :=
  f.valid k u && f.p ≤ A && f.q ≤ B && f.start ≤ R &&
    (f.bands u).any (fun I => f.limit I.lo ≤ L && H ≤ f.limit I.hi)

theorem Front.check_sound {f : Front} {k u A B : ℕ} {R L H r C : ℚ}
    (h : f.check k u A B R L H = true) (hr : R ≤ r) (hl : L ≤ C) (hh : C ≤ H) :
    Accept k u A B r C := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hv,hp⟩,hq⟩,hs⟩,I,hI,hL,hH⟩ := h
  exact ⟨f,hv,hp,hq,hs.trans hr,I,hI,hL.trans hl,hh.trans hH⟩

theorem Accept.nonneg {k u A B : ℕ} {R C : ℚ} (h : Accept k u A B R C) : 0 ≤ C := by
  obtain ⟨f,_,_,_,_,I,_,hL,_⟩ := h
  apply le_trans _ hL
  unfold Front.limit ratio
  positivity

/-- The integral comparison target is a multiple of three. Subtracting
m gives an actual positive unit, with no appeal to negative walks. -/
theorem Accept.shift {k u A B x a b m w : ℕ} {d : ℚ}
    (ha : A+2 ≤ a) (hb : B ≤ b)
    (hx : 0 < x) (hr : x % 2^k = u) (hm : m%3 ≠ 0)
    (hw : w%3 = 0) (he : (x:ℚ)+d = ratio a b * w)
    (h : Accept k u A B (ratio a b) (d - ratio a b * m)) :
    ∃ y : ℕ, Runs x a b y ∧ y+m = w := by
  have hm' : m ≤ w := by
    have hp : (0:ℚ) < x := by exact_mod_cast hx
    have hle : (m:ℚ) ≤ w := by
      apply le_of_mul_le_mul_left _ (ratio_pos a b)
      linarith [h.nonneg]
    exact_mod_cast hle
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hm'
  refine ⟨y,h.sound ha hb hx hr (by omega) ?_,by omega⟩
  rw [hy,Nat.cast_add] at he
  linarith

end Bounds
