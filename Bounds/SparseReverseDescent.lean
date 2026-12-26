import Bounds.SparseReverseChoice
import Bounds.InvVerified

/-!
The reverse descent carrying both exponent budgets. A shadow detected
at x adds e/r to the displacement. Its denominator budget includes all
b preceding halvings, even though the current path will be discarded.
-/

namespace Bounds.Sparse.Reverse
open RelaxedCollatz
open Bounds.Inverse (Near Local cost limit)

theorem stage (loc : Local) {y : ℕ} (hy : limit ≤ y)
    {d : ℚ} (fuel : ℕ)
    {x a b J : ℕ} (hx : x%3 ≠ 0) (p : Runs x a b y)
    (hm : 8 ≤ cap * ratio a b) (hr : ratio a b ≤ 4)
    (hf : ratio a b ≤ 999/1000 + fuel/2000)
    (hl : ratio a b*y - x ≤ 12/5 - ratio a b/10)
    (hu : (x:ℚ) ≤ ratio a b * (y-d))
    (tr : Trace J a b ((y:ℚ)-x/ratio a b)) :
    Drop y (a+b + 200*fuel) (J+fuel+1) ∨
      ∃ A s e, s ≤ a+b + 200*fuel + 200 ∧ d+1/8 ≤ e ∧ e ≤ 481/100 ∧
        Near y s e 4 ∧ 1/2 ≤ ratio A s ∧ Trace (J+fuel+1) A s e := by
  induction fuel generalizing x a b J with
  | zero =>
    simp only [Nat.cast_zero,zero_div,add_zero] at hf
    have r := finish hx p hm hf (by linarith [ratio_pos a b]) tr
    exact .inl (r.weaken (by omega) (by omega))
  | succ fuel ih =>
    by_cases h : ratio a b ≤ 999/1000
    · have r := finish hx p hm h (by linarith [ratio_pos a b]) tr
      exact .inl (r.weaken (by omega) (by omega))
    have half : 1/2 ≤ ratio a b := by linarith
    have hpos := ratio_pos a b
    have hs : limit ≤ 2*x := by
      have hl' : (20:ℚ) ≤ limit := by norm_num [limit]
      have hy' : (limit:ℚ) ≤ y := by exact_mod_cast hy
      suffices (limit:ℚ) ≤ 2*x by exact_mod_cast this
      linarith [mul_le_mul_of_nonneg_right (le_of_not_ge h) (Nat.cast_nonneg (α:=ℚ) y)]
    rcases loc x hs hx with ⟨i,j,z,hz,q,hc,hr',hu',hl'⟩ | ⟨s,e,hc,he,he',near⟩
    · have hs' := ratio_pos i j
      have gap : ratio (i+a) (j+b) + 1/2000 ≤ ratio a b := by
        rw [ratio_append]
        linarith [mul_le_mul_of_nonneg_right hr' hpos.le]
      have hl'' : ratio (i+a) (j+b)*y - z ≤ 12/5-ratio (i+a) (j+b)/10 := by
        rw [ratio_append]
        linarith [mul_le_mul_of_nonneg_left hl hs'.le]
      have hu'' : (z:ℚ) ≤ ratio (i+a) (j+b)*(y-d) := by
        rw [ratio_append,mul_assoc]
        exact hu'.trans (mul_le_mul_of_nonneg_left hu hs'.le)
      have hm' : 8 ≤ cap * ratio (i+a) (j+b) := by
        rw [ratio_append]
        have hmin := short_lower (show i ≤ 200 by omega) j
        linarith [mul_le_mul_of_nonneg_left half
          (show (0:ℚ) ≤ cap*ratio i j by linarith)]
      push_cast at hf
      rcases ih hz (q.append p) hm' (by linarith) (by linarith) hl'' hu''
          (tr.step half hr hc hu' hl') with hg | ⟨A,s,e,hc',lo,up,h',ha,exp⟩
      · exact .inl (hg.weaken (by omega) (by omega))
      · exact .inr ⟨A,s,e,by omega,lo,up,h',ha,exp.pad (by omega)⟩
    · let d' := (y:ℚ) - (x-e)/ratio a b
      have heq : ratio a b * (y-d') = x-e := by unfold d'; field_simp; ring
      have lower : d+1/8 ≤ d' := by
        apply le_of_mul_le_mul_left _ hpos
        linarith
      have upper : d' ≤ 481/100 := by
        apply le_of_mul_le_mul_left _ hpos
        linarith
      have more := tr.shadow half hr hc he he' near
      obtain ⟨k,w,hk,hw⟩ := near
      refine .inr ⟨a,b+s,d',by omega,lower,upper,⟨k+a,w,?_,?_⟩,?_,more.pad (by omega)⟩
      · rw [Nat.add_comm b,ratio_append]
        linarith [mul_le_mul_of_nonneg_right hk hpos.le]
      · rw [Nat.add_comm b,ratio_append,mul_assoc,heq,hw]
      · rw [ratio_shift]
        exact half.trans (le_mul_of_one_le_right hpos.le (one_le_pow₀ (by norm_num)))

theorem iterate (loc : Local) (fuel : ℕ) :
    ∃ K : ℕ, ∀ y A s J d, limit ≤ y → y%3 ≠ 0 → 1/2 ≤ d → d ≤ 481/100 →
      Near y s d 4 → 1/2 ≤ ratio A s → Trace J A s d → 5/2 < d + fuel/8 →
      Drop y (K*(s+Nat.log 2 y + 1)) (J+fuel*8001+1) := by
  induction fuel with
  | zero =>
    refine ⟨100,?_⟩
    intro y A s J d hy hy' hd hd' h ha tr hn
    simp only [Nat.cast_zero,zero_div,add_zero] at hn
    exact ((replace hy hy' hd hd' h ha tr).resolve_right (fun h => hn.not_ge h.1)).weaken
      (by unfold cost; omega) (by omega)
  | succ n ih =>
    obtain ⟨K,hK⟩ := ih
    refine ⟨2000000+K*2000000,?_⟩
    intro y A s J d hy hy' hd hd' h ha tr hn
    have hb : cost y s + 200*8000 ≤ (2000000+K*2000000)*(s+Nat.log 2 y + 1) := by
      rw [Nat.add_mul]
      unfold cost
      omega
    rcases replace hy hy' hd hd' h ha tr with h|⟨_,a,b,x,hx,p,hc,hm,hr,he,eq,exp⟩
    · exact h.weaken (by omega) (by omega)
    have dis : (y:ℚ)-x/ratio a b = d := by
      rw [← eq,mul_div_cancel_left₀ _ (ratio_pos a b).ne']
      ring
    rw [← dis] at exp
    rcases stage loc hy (d:=d) 8000 hx p hm hr (by norm_num; linarith)
      (by linarith) (by linarith) exp with hg | ⟨A',s',e,hc',he',top,h',ha',tr'⟩
    · exact hg.weaken (by omega) (by omega)
    push_cast at hn
    apply (hK y A' s' _ e hy hy' (by linarith) top h' ha' tr' (by linarith)).weaken
    · rw [Nat.add_mul, Nat.mul_assoc K]
      exact le_trans (Nat.mul_le_mul_left K (by unfold cost at hc; omega)) (Nat.le_add_left _ _)
    · omega

/-- Reverse sparse path input. The first endpoint is a unit too.
All exponent bounds refer to the resulting ordinary forward expansion. -/
theorem descent :
    ∃ K : ℕ, ∀ y, limit ≤ y → y%3 ≠ 0 → Drop y (K*Nat.log 2 y) 140000 := by
  obtain ⟨K,hK⟩ := iterate Inverse.loc 17
  refine ⟨200+K*202,?_⟩
  intro y hy hu
  have hlog : 1 ≤ Nat.log 2 y := Nat.log_pos (by decide) (by unfold limit at hy; omega)
  have lo : 1/2 ≤ ratio 0 0 := by rw [ratio_zero]; norm_num
  have up : ratio 0 0 ≤ 4 := by rw [ratio_zero]; norm_num
  rcases Inverse.loc y (by omega) hu with ⟨a,b,x,hx,p,hc,hr,he,he'⟩ | ⟨s,d,hc,hl,hh,h⟩
  · have e := (empty y).step lo up hc he he'
    simp only [Nat.add_zero] at e
    apply (finish hx p (by linarith [short_lower (show a ≤ 200 by omega) b]) hr
      (by linarith [ratio_pos a b]) e).weaken
    · rw [Nat.add_mul]
      omega
    · decide
  · have tr := (empty y).shadow lo up hc hl hh h
    simp only [Nat.zero_add,ratio_zero,div_one,sub_sub_cancel] at tr
    obtain ⟨k,w,hk,hw⟩ := h
    have ha : 1/2 ≤ ratio 0 s := by
      have hp : (1:ℚ) ≤ 2^s := one_le_pow₀ (by norm_num)
      rw [ratio,pow_zero,div_one]
      linarith
    apply (hK y 0 s 1 d hy hu hl (by linarith) ⟨k,w,by linarith,hw⟩ ha tr
      (by norm_num; linarith)).weaken
    · rw [Nat.add_mul,Nat.mul_assoc K]
      exact le_trans (Nat.mul_le_mul_left K (by omega)) (Nat.le_add_left _ _)
    · decide

end Bounds.Sparse.Reverse
