import Bounds.InvPrecision
import Bounds.Double

/-! Realize a checked tile by actual reachable endpoints. A tile with t = 0
encodes a signed inverse suffix ending at zero, but its lift is positive
by the exact ternary valuation. -/

namespace Bounds.Inverse
open RelaxedCollatz

theorem scale_eq (g : Tile) {k b : ℕ} (hj : g.j ≤ k) (hl : g.l ≤ b) :
    ratio (k-g.j) (b-g.l) = g.f * ratio k b := by
  have e : ratio k b = ratio g.j g.l * ratio (k-g.j) (b-g.l) := by
    rw [← ratio_append,Nat.add_sub_of_le hj,Nat.add_sub_of_le hl]
  rw [e,← mul_assoc]
  have h : g.f * ratio g.j g.l = 1 := by
    unfold Tile.f ratio
    field_simp
  rw [h,one_mul]

theorem divide_eq (g : Tile) {k b s y w : ℕ} {d : ℚ}
    (hl : s+g.l ≤ b) (he : ratio k s*(y-d) = w) :
    g.f*ratio k b*((y:ℚ)-d) = 3^g.j*(2^(b-g.l-s)*w) := by
  have h : (2:ℚ)^b = 2^g.l * 2^(b-g.l-s) * 2^s := by
    rw [← pow_add,← pow_add,show g.l+(b-g.l-s)+s = b by omega]
  rw [← he]
  unfold Tile.f ratio
  rw [h]
  field_simp

def Tile.x (g : Tile) (u : ℕ) := g.m + 3^g.j*u
def Tile.z (g : Tile) (u : ℕ) := g.t + 3^(g.j-g.p.a)*(2^g.p.b*u)

theorem Tile.tail {g : Tile} (u : ℕ)
    (ha : g.p.a ≤ g.j)
    (hc : 3^g.p.a*g.t + g.p.c = 2^g.p.b*g.m) :
    Runs (g.z u) g.p.a g.p.b (g.x u) := by
  have hp : g.p.Sound := decode_sound 20 g.w
  apply hp
  unfold z x
  rw [Nat.mul_add,← Nat.mul_assoc _ (3^(g.j-g.p.a)),← pow_add,Nat.add_sub_of_le ha]
  rw [Nat.mul_add (2^g.p.b)]
  rw [← hc]
  ring

theorem tile_path {direct : Bool} {g : Tile} {y s k b w : ℕ} {d : ℚ}
    (hy : y%3 ≠ 0) (hd : 1/2 ≤ d)
    (hk : 11 ≤ k) (hb : s+16 ≤ b) (hw : w%3 ≠ 0)
    (he : ratio k s*(y-d) = w)
    (h : g.Fits direct (ratio k b) (ratio k b*d)) :
    if direct then Dec y (k+b+20) else Switch y (k+b+20) d := by
  obtain ⟨_,hj,hl,hm,hm',ha,hb',hc,hr,⟨I,hI,hL,hH⟩,hs⟩ := h
  let u := 2^(b-g.l-s)*w
  have hscale := scale_eq g (k:=k) (b:=b) (by omega) (by omega)
  have hdiv : ratio (k-g.j) (b-g.l)*((y:ℚ)-d) = 3^g.j*(u:ℚ) := by
    unfold u
    push_cast
    rw [hscale]
    exact divide_eq g (by omega) he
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
  split at hs <;> rename_i heq
  · rw [if_pos heq]
    obtain ⟨hj',ht,hr'⟩ := hs
    have hz : g.z u%3 ≠ 0 := by
      have h3 : 3 ∣ 3^(g.j-g.p.a)*(2^g.p.b*u) :=
        dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
      rw [Tile.z,Nat.add_mod,Nat.mod_eq_zero_of_dvd h3,Nat.add_zero,Nat.mod_mod]
      exact ht
    apply (finish (d:=0) le_rfl hz q (by rw [hrat]; exact hr')
      (by rw [sub_zero]; exact ratio_lower q (by omega))).weaken hh
  · rw [if_neg heq]
    obtain ⟨hj',ht,hr'⟩ := hs
    have hz : g.z u = 2^g.p.b*u := by simp [Tile.z,ht,hj']
    refine ⟨_,_,_,by rw [hz]; exact unit_mul (unit_mul hw _) _,q,hh,?_,?_,?_⟩
    · rw [hrat]
      have hpos := ratio_pos (g.p.a+(k-g.j)) (g.p.b+(b-g.l))
      rw [hrat] at hpos
      linarith [mul_le_mul_of_nonneg_left hd hpos.le]
    · rw [hrat]
      linarith
    · rw [ratio_append,mul_assoc,hdiv,hz,hj']
      unfold u
      push_cast
      unfold ratio
      field_simp

theorem rep : Replace := by
  intro y s d hy hu hl hd h
  obtain ⟨k,b,w,hk,hb,hc,hl',hh',hw,he⟩ := normalize hy hl hd h
  rcases le_total (5/2:ℚ) d with h'|h'
  · obtain ⟨g,hg⟩ := cover_sound tiles_checked.1 hl' hh' (by norm_num) h' hd
    exact .inl (Dec.weaken (tile_path hu hl hk hb hw he hg) hc)
  · obtain ⟨g,hg⟩ := cover_sound tiles_checked.2 hl' hh' (by norm_num) hl h'
    obtain ⟨a,b',z,hz,p,hp,rest⟩ := tile_path hu hl hk hb hw he hg
    exact .inr ⟨h',a,b',z,hz,p,hp.trans hc,rest⟩

end Bounds.Inverse
