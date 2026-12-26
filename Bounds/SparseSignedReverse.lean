import Bounds.SparseSignedPrecision
import Bounds.SparseReverseDescent

/-!
The inverse descent on a ternary surrogate. Only the normalization step
needs a valuation estimate in terms of the actual signed target.
-/

namespace Bounds.Signed.Backward
open RelaxedCollatz
open Bounds.Inverse (Near cost limit)
open Bounds.Sparse.Reverse (Drop Switch Trace tile empty)

variable {c : ℤ} {y Y T : ℕ}

theorem normalize (lift : Lift 3 c y Y T) (hy : 0 < y) (hc : 10*c.natAbs ≤ y)
    {s : ℕ} {d : ℚ} (hY : limit ≤ Y) (hl : 1/2 ≤ d)
    (hd : d ≤ 481/100) (h : Near Y s d 4) (ht : s+Nat.log 2 y+2 ≤ T) :
    ∃ k b w : ℕ, 11 ≤ k ∧ s+16 ≤ b ∧ k+b+20 ≤ cost y s ∧
      1 ≤ ratio k b ∧ ratio k b ≤ 2 ∧ w%3 ≠ 0 ∧ ratio k s*(Y-d) = w := by
  obtain ⟨k,w,hw,hr,he⟩ := Inverse.exact_val hY hd h
  have hkw : 531441*2^s ≤ 4*3^k := by
    suffices (531441:ℚ)*2^s ≤ 4*3^k by exact_mod_cast this
    unfold ratio at hr
    field_simp at hr
    linarith
  have hk : 11 ≤ k := by
    by_contra! hn
    have h1 := Nat.pow_le_pow_right (by decide : 0<3) (show k≤10 by omega)
    have hp : 1 ≤ 2^s := Nat.one_le_pow _ _ (by decide)
    omega
  have eq : ((2^s:ℕ):ℚ)*(Y+ -d) = ((3:ℕ):ℚ)^k*w := by
    rw [← he]
    unfold ratio
    push_cast
    field_simp
    ring
  have hk' := lift.valuation (by decide) hy hc (by positivity) (le_refl (2^s))
    (abs_le.mpr ⟨by linarith,by linarith⟩) eq ht
  let b := Nat.clog 2 (3^k)
  have hb : 3^k ≤ 2^b := Nat.le_pow_clog (by decide) _
  have hb' : b ≤ 2*k := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) k
  have hlow : s+16 ≤ b := by
    refine (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ?_
    rw [pow_add]
    omega
  refine ⟨k,b,w,hk,hlow,by unfold cost; omega,?_,?_,hw,he⟩
  · unfold ratio
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hb
  · have hp : 1 < 3^k := by exact Nat.one_lt_pow (by omega) (by decide)
    have ht : 2^(b-1) < 3^k := Nat.pow_pred_clog_lt_self (by decide) hp
    have ht' : 2^b ≤ 2*3^k := by
      rw [show b = (b-1)+1 by omega,pow_succ']
      omega
    unfold ratio
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast ht'

theorem replace (lift : Lift 3 c y Y T) (hy : 0 < y) (hc : 10*c.natAbs ≤ y)
    {A s J : ℕ} {d : ℚ} (hY : limit ≤ Y) (hu : Y%3 ≠ 0)
    (hl : 1/2 ≤ d) (hd : d ≤ 481/100)
    (h : Near Y s d 4) (ha : 1/2 ≤ ratio A s) (tr : Trace J A s d)
    (ht : s+Nat.log 2 y+2 ≤ T) :
    Drop Y (cost y s) (J+1) ∨ (d ≤ 5/2 ∧ Switch Y (cost y s) J d) := by
  obtain ⟨k,b,w,hk,hb,hc,hl',hh',hw,he⟩ := normalize lift hy hc hY hl hd h ht
  rcases le_total (5/2:ℚ) d with h'|h'
  · obtain ⟨g,hg⟩ := Inverse.cover_sound Inverse.tiles_checked.1 hl' hh' (by norm_num) h' hd
    exact .inl (Drop.weaken (tile hu hl hd hk hb hw he hh' hg ha tr) hc le_rfl)
  · obtain ⟨g,hg⟩ := Inverse.cover_sound Inverse.tiles_checked.2 hl' hh' (by norm_num) hl h'
    obtain ⟨a,b',z,hz,p,hp,rest⟩ := tile hu hl hd hk hb hw he hh' hg ha tr
    exact .inr ⟨h',a,b',z,hz,p,hp.trans hc,rest⟩

theorem iterate (fuel : ℕ) :
    ∃ K : ℕ, ∀ {c : ℤ} {y Y T A s J : ℕ} {d : ℚ}, Lift 3 c y Y T → 0 < y →
      10*c.natAbs ≤ y → limit ≤ Y → Y%3 ≠ 0 → 1/2 ≤ d → d ≤ 481/100 →
      Near Y s d 4 → 1/2 ≤ ratio A s → Trace J A s d → 5/2 < d + fuel/8 →
      K*(s+Nat.log 2 y+1) ≤ T →
      Drop Y (K*(s+Nat.log 2 y+1)) (J+fuel*8001+1) := by
  induction fuel with
  | zero =>
    refine ⟨100,?_⟩
    intro c y Y T A s J d lift hy hc hY hu hd hd' h ha tr hn ht
    simp only [Nat.cast_zero,zero_div,add_zero] at hn
    exact ((replace lift hy hc hY hu hd hd' h ha tr (by omega)).resolve_right
      (fun h => hn.not_ge h.1)).weaken (by unfold cost; omega) (by omega)
  | succ n ih =>
    obtain ⟨K,hK⟩ := ih
    refine ⟨2000000+K*2000000,?_⟩
    intro c y Y T A s J d lift hy hc hY hu hd hd' h ha tr hn ht
    rw [Nat.add_mul,Nat.mul_assoc K] at ht ⊢
    have hb : cost y s + 200*8000 ≤ 2000000*(s+Nat.log 2 y + 1) := by
      unfold cost
      omega
    rcases replace lift hy hc hY hu hd hd' h ha tr (by omega) with
      h|⟨_,a,b,x,hx,p,hc',hm,hr,he,eq,exp⟩
    · exact h.weaken (by omega) (by omega)
    have dis : (Y:ℚ)-x/ratio a b = d := by
      rw [← eq,mul_div_cancel_left₀ _ (ratio_pos a b).ne']
      ring
    rw [← dis] at exp
    rcases Sparse.Reverse.stage Inverse.loc hY (d:=d) 8000 hx p hm hr
        (by norm_num; linarith) (by linarith) (by linarith) exp with
        hg | ⟨A',s',e,hc'',he',top,h',ha',tr'⟩
    · exact hg.weaken (by omega) (by omega)
    push_cast at hn
    have hle := Nat.mul_le_mul_left K (show s'+Nat.log 2 y+1 ≤
      2000000*(s+Nat.log 2 y+1) by unfold cost at hc'; omega)
    have hres := hK lift hy hc hY hu (by linarith) top h' ha' tr' (by linarith) (by omega)
    exact hres.weaken (by omega) (by omega)

theorem descent :
    ∃ K : ℕ, 0 < K ∧ ∀ {c : ℤ} {y Y T : ℕ}, Lift 3 c y Y T → 0 < y →
      10*c.natAbs ≤ y → limit ≤ Y → Y%3 ≠ 0 → K*(Nat.log 2 y+1) ≤ T →
      Drop Y (K*(Nat.log 2 y+1)) 140000 := by
  obtain ⟨K,hK⟩ := iterate 17
  refine ⟨200+K*201,by omega,?_⟩
  intro c y Y T lift hy hc hY hu ht
  rw [Nat.add_mul,Nat.mul_assoc K] at ht ⊢
  have lo : 1/2 ≤ ratio 0 0 := by rw [Sparse.ratio_zero]; norm_num
  have up : ratio 0 0 ≤ 4 := by rw [Sparse.ratio_zero]; norm_num
  rcases Inverse.loc Y (by omega) hu with ⟨a,b,x,hx,p,hb,hr,he,he'⟩ | ⟨s,d,hb,hl,hh,h⟩
  · have e := (empty Y).step lo up hb he he'
    simp only [Nat.add_zero] at e
    have hmin := Sparse.Reverse.short_lower (show a ≤ 200 by omega) b
    exact (Sparse.Reverse.finish hx p (by linarith) hr
      (by linarith [ratio_pos a b]) e).weaken (by omega) (by decide)
  · have tr := (empty Y).shadow lo up hb hl hh h
    simp only [Nat.zero_add,Sparse.ratio_zero,div_one,sub_sub_cancel] at tr
    obtain ⟨k,w,hk,hw⟩ := h
    have ha : 1/2 ≤ ratio 0 s := by
      have hp : (1:ℚ) ≤ 2^s := one_le_pow₀ (by norm_num)
      rw [ratio,pow_zero,div_one]
      linarith
    have hle := Nat.mul_le_mul_left K (show s+Nat.log 2 y+1 ≤ 201*(Nat.log 2 y+1) by omega)
    have res := hK lift hy hc hY hu hl (by linarith) ⟨k,w,by linarith,hw⟩ ha tr
      (by norm_num; linarith) (by omega)
    exact res.weaken (by omega) (by decide)

end Bounds.Signed.Backward
