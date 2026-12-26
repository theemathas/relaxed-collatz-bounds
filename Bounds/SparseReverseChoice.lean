import Bounds.SparseReverseTrace
import Bounds.InvReplace

/-!
A fresh replacement uses at least as many up steps and halvings as the
previous trace needs. A terminal inverse suffix changes the displacement
by an integral multiple of the reciprocal of the new ratio.
-/

namespace Bounds.Sparse.Reverse
open RelaxedCollatz
open Bounds.Inverse (Near Tile cost limit)

def Drop (y n s : ℕ) : Prop :=
  ∃ a b x, x%3 ≠ 0 ∧ Runs x a b y ∧ a+b ≤ n ∧
    2001*x ≤ 2000*y ∧ y ≤ cap*x ∧
    1 ≤ cap * ratio a b ∧ ratio a b ≤ 1 ∧
    Expansion s (cap*cap) n (ratio a b*y-x)

theorem Drop.weaken {y n s n' s' : ℕ} (p : Drop y n s)
    (hn : n ≤ n') (hs : s ≤ s') : Drop y n' s' := by
  obtain ⟨a,b,x,hx,h,c,h1,h2,lo,up,e⟩ := p
  exact ⟨a,b,x,hx,h,c.trans hn,h1,h2,lo,up,e.weaken (Nat.mul_pos cap_pos cap_pos) hs hn⟩

theorem finish {y a b x s : ℕ} (hx : x%3 ≠ 0) (p : Runs x a b y)
    (hl : 8 ≤ cap * ratio a b) (hu : ratio a b ≤ 999/1000)
    (hc : ratio a b*y-x ≤ 5) (tr : Trace s a b ((y:ℚ)-x/ratio a b)) :
    Drop y (a+b) s := by
  have h1 : 1 ≤ cap * ratio a b := by linarith
  have h2 : ratio a b ≤ 1 := by linarith
  refine ⟨a,b,x,hx,p,le_rfl,?_,?_,h1,h2,?_⟩
  · suffices (2001:ℚ)*x ≤ 2000*y by exact_mod_cast this
    have hy : (0:ℚ) ≤ y := by positivity
    linarith [offset_nonneg p (by omega),mul_le_mul_of_nonneg_right hu hy]
  · suffices (y:ℚ) ≤ cap*x by exact_mod_cast this
    have hx' : (1:ℚ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
    have he : ratio a b*y ≤ 8*x := by linarith
    have hy : (0:ℚ) ≤ y := by positivity
    linarith [mul_le_mul_of_nonneg_right hl hy,
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℚ) cap)]
  · have h := tr.reflect h1 h2
    rw [mul_sub,mul_div_cancel₀ _ (ratio_pos a b).ne'] at h
    exact h

def Switch (y n s : ℕ) (d : ℚ) : Prop :=
  ∃ a b x, x%3 ≠ 0 ∧ Runs x a b y ∧ a+b ≤ n ∧
    8 ≤ cap * ratio a b ∧ ratio a b ≤ 4 ∧ ratio a b*d ≤ 2 ∧
    ratio a b * (y-d) = x ∧ Trace s a b d

theorem short_lower {i : ℕ} (hi : i ≤ 200) (j : ℕ) :
    256 ≤ cap * ratio i j := by
  rw [ratio,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (cap_pow hi).trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by norm_num)))

/-- The normalization leaves enough room for every previous numerator
exponent, even after spending five trits on a suffix. -/
theorem fresh {A s k b : ℕ} (ha : 1/2 ≤ ratio A s)
    (hb : s+16 ≤ b) (hk : ratio k b ≤ 2) : A+5 ≤ k := by
  rw [ratio,le_div_iff₀ (by positivity)] at ha
  rw [ratio,div_le_iff₀ (by positivity)] at hk
  have h : (2:ℚ)^(s+16) ≤ 2^b := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hb
  apply (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp
  suffices (3:ℚ)^(A+5) ≤ 3^k by exact_mod_cast this
  rw [pow_add] at h ⊢
  linarith [show (0:ℚ) ≤ 2^s by positivity]

theorem subtract_suffix {s a b x y v : ℕ} {d : ℚ}
    (hx : x%3 ≠ 0) (p : Runs x a b y)
    (hl : 8 ≤ cap * ratio a b) (hu : ratio a b ≤ 999/1000)
    (hd : d ≤ 481/100) (hv : v ≤ cap)
    (he : (x:ℚ) = v + ratio a b*(y-d)) (tr : Trace s a b d) :
    Drop y (a+b) (s+1) := by
  have h : ratio a b*d ≤ 5 := by
    linarith [mul_le_mul_of_nonneg_left hd (ratio_pos a b).le]
  refine finish hx p hl hu (by linarith [Nat.cast_nonneg (α:=ℚ) v]) ?_
  have h' : (y:ℚ)-x/ratio a b = d + ((-(v:ℤ)):ℚ)/ratio a b := by
    rw [he]
    push_cast
    have hp := ratio_pos a b
    field_simp
    ring
  rw [h']
  exact tr.add (Trace.term _ _ _ (by rw [Int.natAbs_neg]; exact hv) le_rfl le_rfl
    (by linarith) (by linarith [cap_ge_q]))

theorem tile {direct : Bool} {g : Tile} {y A s J k b w : ℕ} {d : ℚ}
    (hy : y%3 ≠ 0) (hd : 1/2 ≤ d) (hd' : d ≤ 481/100)
    (hk : 11 ≤ k) (hb : s+16 ≤ b) (hw : w%3 ≠ 0)
    (he : ratio k s*(y-d) = w) (hu : ratio k b ≤ 2)
    (h : g.Fits direct (ratio k b) (ratio k b*d))
    (ha' : 1/2 ≤ ratio A s) (tr : Trace J A s d) :
    if direct then Drop y (k+b+20) (J+1) else Switch y (k+b+20) J d := by
  obtain ⟨_,hj,hl,hm,hm',ha,hb',hc,hr,⟨I,hI,hL,hH⟩,hs⟩ := h
  let u := 2^(b-g.l-s)*w
  have hscale := Inverse.scale_eq g (k:=k) (b:=b) (by omega) (by omega)
  have hdiv : ratio (k-g.j) (b-g.l)*((y:ℚ)-d) = 3^g.j*(u:ℚ) := by
    unfold u
    push_cast
    rw [hscale]
    exact Inverse.divide_eq g (by omega) he
  have hxm : g.x u % 128 = g.m := by
    have hdv : 128 ∣ 3^g.j*u := by
      apply dvd_mul_of_dvd_right
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 7 ≤ b-g.l-s)) _
    rw [Tile.x,Nat.add_mod,Nat.mod_eq_zero_of_dvd hdv,Nat.add_zero,Nat.mod_mod,
      Nat.mod_eq_of_lt hm']
  have hcoord : ratio (k-g.j) (b-g.l)*y - g.x u =
      g.f*(ratio k b*d)-g.m := by
    rw [Tile.x,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [hscale] at hdiv ⊢
    linarith
  have p : Runs (g.x u) (k-g.j) (b-g.l) y := by
    apply prescribed_counts (by unfold Tile.x; omega) hy (by omega)
    · rw [← Paper.rescale,hscale]
      linarith
    · refine ⟨I,by rw [hxm]; exact hI,?_⟩
      rw [← Paper.rescale]
      unfold coord Band.has
      constructor <;> linarith
  have q := (g.tail u ha hc).append p
  have hh : g.p.a + (k-g.j) + (g.p.b + (b-g.l)) ≤ k+b+20 := by omega
  have hrat : ratio (g.p.a+(k-g.j)) (g.p.b+(b-g.l)) =
      g.f*ratio k b*ratio g.p.a g.p.b := by
    rw [ratio_append,hscale,mul_comm]
  have hmin : 8 ≤ cap * ratio (g.p.a+(k-g.j)) (g.p.b+(b-g.l)) := by
    rw [hrat]
    have h1 := short_lower (show g.p.a ≤ 200 by omega) g.p.b
    have h2 := mul_le_mul_of_nonneg_right hr (show 0 ≤ (cap:ℚ)*ratio g.p.a g.p.b by linarith)
    linarith
  have z_eq : (g.z u:ℚ) =
      g.t + ratio (g.p.a+(k-g.j)) (g.p.b+(b-g.l))*(y-d) := by
    rw [ratio_append,mul_assoc,hdiv,Tile.z]
    push_cast
    unfold ratio
    rw [show (3:ℚ)^g.j = 3^g.p.a * 3^(g.j-g.p.a) by rw [← pow_add,Nat.add_sub_of_le ha]]
    field_simp
  have ha0 := fresh ha' hb hu
  have e : Trace J (g.p.a+(k-g.j)) (g.p.b+(b-g.l)) d := tr.mono (by omega) (by omega)
  split at hs <;> rename_i heq
  · rw [if_pos heq]
    obtain ⟨hj',ht,hr'⟩ := hs
    have hz : g.z u%3 ≠ 0 := by
      have h3 : 3 ∣ 3^(g.j-g.p.a)*(2^g.p.b*u) :=
        dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
      rw [Tile.z,Nat.add_mod,Nat.mod_eq_zero_of_dvd h3,Nat.add_zero,Nat.mod_mod]
      exact ht
    have hv : g.t ≤ cap := by
      have h₁ := Nat.le_mul_of_pos_left g.t (by positivity : 0 < 3^g.p.a)
      have h₂ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hb') hm'.le
      have h₃ : 256*2^10 ≤ cap := by exact_mod_cast cap_dyad (show 10 ≤ 200 by decide)
      omega
    exact (subtract_suffix hz q hmin (by rw [hrat]; exact hr') hd' hv z_eq e).weaken hh le_rfl
  · rw [if_neg heq]
    obtain ⟨hj',ht,hr'⟩ := hs
    have hz : g.z u = 2^g.p.b*u := by simp [Tile.z,ht,hj']
    refine ⟨_,_,_,by rw [hz]; exact Inverse.unit_mul (Inverse.unit_mul hw _) _,
      q,hh,hmin,?_,?_,?_,e⟩
    · rw [hrat]
      have hpos := ratio_pos (g.p.a+(k-g.j)) (g.p.b+(b-g.l))
      rw [hrat] at hpos
      linarith [mul_le_mul_of_nonneg_left hd hpos.le]
    · rw [hrat]
      linarith
    · rw [ht,Nat.cast_zero,zero_add] at z_eq
      exact z_eq.symm

theorem replace {y A s J : ℕ} {d : ℚ}
    (hy : limit ≤ y) (hu : y%3 ≠ 0) (hl : 1/2 ≤ d) (hd : d ≤ 481/100)
    (h : Near y s d 4) (ha : 1/2 ≤ ratio A s) (tr : Trace J A s d) :
    Drop y (cost y s) (J+1) ∨ (d ≤ 5/2 ∧ Switch y (cost y s) J d) := by
  obtain ⟨k,b,w,hk,hb,hc,hl',hh',hw,he⟩ := Inverse.normalize hy hl hd h
  rcases le_total (5/2:ℚ) d with h'|h'
  · obtain ⟨g,hg⟩ := Inverse.cover_sound Inverse.tiles_checked.1 hl' hh' (by norm_num) h' hd
    exact .inl (Drop.weaken (tile hu hl hd hk hb hw he hh' hg ha tr) hc le_rfl)
  · obtain ⟨g,hg⟩ := Inverse.cover_sound Inverse.tiles_checked.2 hl' hh' (by norm_num) hl h'
    obtain ⟨a,b',z,hz,p,hp,rest⟩ := tile hu hl hd hk hb hw he hh' hg ha tr
    exact .inr ⟨h',a,b',z,hz,p,hp.trans hc,rest⟩

end Bounds.Sparse.Reverse
