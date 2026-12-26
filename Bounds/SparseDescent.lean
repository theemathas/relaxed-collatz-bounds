import Bounds.SparseChoice
import Bounds.Descent

/-!
A sparse version of the forward descent proof. We keep s terms and an
exponent budget n separately from the actual path counts. At a shadow
the previous path can be discarded, but its contribution to d stays in
the expansion. A pass can spend O(log x) operations, yet adds only a
bounded number of terms independent of x.
-/

namespace Bounds.Sparse
open RelaxedCollatz

/-- Append short words, then either stop or replace the path. -/
theorem stage (localRule : LocalRule) (choices : ChoiceRule)
    {x : ℕ} (hx : 50000 ≤ x) (hx4 : x%4 = 3)
    {d : ℚ} (hd : 1 ≤ d) (hd' : d ≤ 5/2)
    (fuel : ℕ) {n s a b y : ℕ} (p : Runs x a b y) (hn : a+b ≤ n) (ha : 12 ≤ a)
    (hl : 1/128 ≤ ratio a b) (hu : ratio a b ≤ cap)
    (hf : 1001/1000 ≤ ratio a b + fuel/128000)
    (h1 : (x:ℚ)+d-ratio a b/2 ≤ ratio a b*y)
    (h2 : ratio a b*y ≤ (x:ℚ)+d+3*ratio a b-7/256)
    (exp : Expansion s cap n (ratio a b*y-x)) :
    ∃ d' : ℚ, d+1/256 ≤ d' ∧ Outcome x (n+200*fuel+307) (s+fuel+2) d' := by
  induction fuel generalizing n s a b y with
  | zero =>
    have t := finish hx p hn (by push_cast at hf; linarith) hu (by linarith) exp
    exact ⟨d+1/256,le_rfl,.inl (t.weaken (by omega) (by omega))⟩
  | succ fuel ih =>
    by_cases hg : 1001/1000 ≤ ratio a b
    · have t := finish hx p hn hg hu (by linarith) exp
      exact ⟨d+1/256,le_rfl,.inl (t.weaken (by omega) (by omega))⟩
    have hr := ratio_pos a b
    have up : ratio a b ≤ 2 := by linarith
    rcases localRule y with ⟨i,j,z,q,hq,hs,he,he'⟩ | ⟨i,j,e,shadow,_⟩
    · have gain : ratio a b + 1/128000 ≤ ratio (a+i) (b+j) := by
        rw [ratio_append]
        linarith [mul_le_mul_of_nonneg_left hs hr.le]
      have low : 1/128 ≤ ratio (a+i) (b+j) := by linarith
      have high : ratio (a+i) (b+j) ≤ cap := by
        rw [ratio_append]
        exact (mul_le_mul_of_nonneg_right up (ratio_pos _ _).le).trans (cap_short hq)
      have fg : 1001/1000 ≤ ratio (a+i) (b+j) + fuel/128000 := by
        push_cast at hf
        linarith
      have L : (x:ℚ)+d-ratio (a+i) (b+j)/2 ≤ ratio (a+i) (b+j)*z := by
        rw [ratio_append] at gain ⊢
        linarith [mul_le_mul_of_nonneg_left he hr.le]
      have U : ratio (a+i) (b+j)*z ≤ (x:ℚ)+d+3*ratio (a+i) (b+j)-7/256 := by
        rw [ratio_append]
        linarith [mul_le_mul_of_nonneg_left he' hr.le]
      have more : Expansion (s+1) cap (n+200) (ratio (a+i) (b+j)*z-x) := by
        rw [show ratio (a+i) (b+j)*z-x = (ratio a b*y-x)+ratio a b*(ratio i j*z-y) by
          rw [ratio_append]; ring]
        exact (exp.mono le_rfl (by omega)).add
          ((short_term hq he he' hl up).mono le_rfl (by omega))
      obtain ⟨d',h',out⟩ := ih (p.append q) (by omega) (by omega) low high fg L U more
      exact ⟨d',h',out.weaken (by omega) (by omega)⟩
    · let d' := ratio a b * (y+e) - x
      have more : Expansion (s+1) cap (n+200) d' := by
        rw [show d' = (ratio a b*y-x)+ratio a b*e by unfold d'; ring]
        exact (exp.mono le_rfl (by omega)).add
          ((shadow_term shadow hl up).mono le_rfl (by omega))
      obtain ⟨hi,he,he',hs,w,hw⟩ := shadow
      have progress : d+1/256 ≤ d' := by
        unfold d'
        linarith [mul_le_mul_of_nonneg_left he hr.le]
      have top : d' ≤ 8 := by
        unfold d'
        linarith [mul_le_mul_of_nonneg_left he' hr.le]
      have eq : (x:ℚ)+d' = ratio (a+i) (b+j) * 2^26 * w := by
        unfold d'
        rw [hw,ratio_append]
        ring
      have low : 1/128 ≤ ratio (a+i) (b+j) := by
        rw [ratio_append]
        linarith [mul_le_mul_of_nonneg_left hs hr.le]
      obtain ⟨h,W,hb,ht,ht',eq'⟩ := normalize low eq
      refine ⟨d',progress,?_⟩
      exact replace choices hx hx4 (by omega) ht ht' (by linarith) top eq' (by omega)
        (more.weaken cap_pos (by omega) (by omega))

/-- A whole loop adds a single term to the expansion of the shadow,
regardless of the number of turns in the loop. -/
theorem pass (localRule : LocalRule) (loopRule : LoopRule) (choices : ChoiceRule)
    {x n s : ℕ} (hx : 50000 ≤ x) (hx4 : x%4 = 3)
    {d : ℚ} (hd : 1 ≤ d) (hd' : d ≤ 5/2) (ready : Ready x n d)
    (exp : Expansion s cap n d) :
    ∃ d' : ℚ, d+1/256 ≤ d' ∧
      Outcome x (n + (2*Nat.log 2 x + 26001000)) (s+130003) d' := by
  obtain ⟨a,b,y,p,h,ha,hr,he⟩ := ready
  have hy := Within.pos (n:=n) (x:=x) (y:=y) ⟨a,b,p,h⟩ (by omega)
  obtain ⟨i,j,z,q,hq,hs,hs'⟩ := loopRule y hy
  have hl := log_bound hx hd' hr he
  have hpos := ratio_pos a b
  have low : 1/128 ≤ ratio (a+i) (b+j) := by
    rw [ratio_append]
    linarith [mul_le_mul_of_nonneg_left hs hpos.le]
  have eq : (x:ℚ)+d = ratio (a+i) (b+j) * (z+1/2) := by
    rw [he,hs',ratio_append,mul_assoc]
  have high : ratio (a+i) (b+j) ≤ 5 := by
    linarith [offset_nonneg (p.append q) (by omega)]
  have more : Expansion (s+1) cap (n+i+j) (ratio (a+i) (b+j)*z-x) := by
    rw [show ratio (a+i) (b+j)*z-x = d + -(ratio (a+i) (b+j)/2) by linarith]
    exact (exp.mono le_rfl (by omega)).add
      ((half_term (by omega) low high).mono le_rfl (by omega))
  obtain ⟨d',hi,out⟩ := stage localRule choices hx hx4 hd hd'
    130000 (p.append q) (by omega) (by omega) low (by linarith [cap_ge_q])
    (by norm_num; linarith) (by linarith) (by linarith) more
  exact ⟨d',hi,out.weaken (by omega) (by omega)⟩

theorem iterate (localRule : LocalRule) (loopRule : LoopRule) (choices : ChoiceRule)
    {x : ℕ} (hx : 50000 ≤ x) (hx4 : x%4 = 3)
    (fuel : ℕ) {n s : ℕ} {d : ℚ} (hd : 1 ≤ d)
    (hf : 5/2 < d + fuel/256) (out : Outcome x n s d) :
    Drop x (n + fuel * (2*Nat.log 2 x + 26001000)) (s + fuel*130003) := by
  induction fuel generalizing n s d with
  | zero =>
    simp only [Nat.cast_zero,zero_div,add_zero] at hf
    exact (out.resolve_right (fun h => hf.not_ge h.1)).weaken (by omega) (by omega)
  | succ fuel ih =>
    rcases out with out | ⟨hd',ready,exp⟩
    · exact out.weaken (by omega) (by omega)
    obtain ⟨d',hi,out'⟩ := pass localRule loopRule choices hx hx4 hd hd' ready exp
    push_cast at hf
    have res := ih (d:=d') (by linarith) (by linarith) out'
    rw [Nat.succ_mul]
    exact res.weaken (by omega) (by omega)

theorem easy {x : ℕ} (h : x%4 ≠ 3) : Short x := by
  by_cases he : x%2 = 0
  · have p := Runs.down (Runs.nil (x/2))
    rw [show 2*(x/2) = x by omega] at p
    have e : (2:ℚ)*((x/2:ℕ):ℚ) = x := by exact_mod_cast (by omega : 2*(x/2) = x)
    exact ⟨0,1,x/2,p,by decide,by norm_num [ratio],
      by norm_num [ratio]; linarith,by norm_num [ratio]; linarith⟩
  · have p := Runs.down (Runs.down (Runs.nil ((3*x+1)/4)))
    rw [show 2*(2*((3*x+1)/4)) = 3*x+1 by omega] at p
    have e : (4:ℚ)*(((3*x+1)/4:ℕ):ℚ) = 3*x+1 := by
      exact_mod_cast (by omega : 4*((3*x+1)/4) = 3*x+1)
    exact ⟨1,2,(3*x+1)/4,.up p,by decide,by norm_num [ratio],
      by norm_num [ratio]; linarith,by norm_num [ratio]; linarith⟩

/-- A short path contributes one term at the identity prefix. -/
theorem start_short {x : ℕ} (hx : 50000 ≤ x) (p : Short x) : Drop x 200 1 := by
  obtain ⟨a,b,y,g,cost,hr,hl,hu⟩ := p
  have exp := short_term (a:=0) (b:=0) cost hl hu
    (by rw [ratio_zero]; norm_num) (by rw [ratio_zero]; norm_num)
  rw [ratio_zero,one_mul] at exp
  exact finish hx g cost hr (by linarith [cap_short cost]) (by linarith) exp

/-- The number of terms is bounded independently of both x and its
logarithm. Both the operation count and every exponent are at most
11 billion times the binary logarithm. -/
theorem descent (localRule : LocalRule) (loopRule : LoopRule) (choices : ChoiceRule)
    (x : ℕ) (hx : 50000 ≤ x) : Drop x (11000000000 * Nat.log 2 x) 51000000 := by
  have hl : 0 < Nat.log 2 x := Nat.log_pos (by decide) (by omega)
  by_cases h : x%4 = 3
  · rcases localRule x with p | ⟨j,k,d,shadow,ready⟩
    · exact (start_short hx p).weaken (by omega) (by decide)
    have exp := shadow_term (a:=0) (b:=0) shadow
      (by rw [ratio_zero]; norm_num) (by rw [ratio_zero]; norm_num)
    rw [ratio_zero,one_mul] at exp
    obtain ⟨_,hd,hd',_⟩ := shadow
    have result := iterate localRule loopRule choices hx h 385 (n:=300) (s:=1) hd
      (by norm_num; linarith) (.inr ⟨hd',ready hx,exp.mono le_rfl (by decide)⟩)
    exact result.weaken (by omega) (by decide)
  · exact (start_short hx (easy h)).weaken (by omega) (by decide)

end Bounds.Sparse
