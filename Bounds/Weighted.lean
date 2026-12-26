import Bounds.Descent
import Bounds.Loops
import Bounds.LocalVerified
import Bounds.ReplaceVerified
import Bounds.Growth

/-! A strengthened descent theorem for the offset bound. Instead of
recording a list of intervals, charge the cumulative halving count with
an arbitrary monotone function. Every long loop costs at most C because
the preceding endpoint gives a comparison congruence. -/

namespace Bounds.Cost
open RelaxedCollatz

structure Charge (W : ℕ → ℚ) (C : ℚ) : Prop where
  large : 1 ≤ C
  mono : Monotone W
  step : ∀ j, W (j+1) ≤ W j+1

theorem Charge.add {W : ℕ → ℚ} {C : ℚ} (h : Charge W C) (j k : ℕ) :
    W (j+k) ≤ W j+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc j k 1]
    push_cast
    linarith [h.step (j+k)]

theorem Charge.bound {W : ℕ → ℚ} {C : ℚ} (h : Charge W C)
    {b j k : ℕ} (hb : b ≤ j+k) : W b ≤ W j+k :=
  (h.mono hb).trans (h.add j k)

structure Local (x : ℕ) (W : ℕ → ℚ) (C : ℚ) : Prop extends Charge W C where
  window : ∀ (a b k t : ℕ) (d : ℚ),
    1 ≤ d → d ≤ 5/2 → 151/1000 ≤ ratio a b →
    (x:ℚ)+d = ratio a (b+k)*t → W (b+k) ≤ W b + C

def Gain (x : ℕ) (W : ℕ → ℚ) (budget : ℚ) : Prop :=
  ∃ a b y, Runs x a b y ∧ 1001/1000 ≤ ratio a b ∧
    ratio a b*y ≤ (x:ℚ)+8+3*ratio a b ∧ W b ≤ budget

def Retry (x : ℕ) (W : ℕ → ℚ) (budget d : ℚ) : Prop :=
  ∃ a b y, Runs x a b y ∧ 12 ≤ a ∧ 151/1000 ≤ ratio a b ∧
    (x:ℚ)+d = ratio a b * (y+1) ∧ W b ≤ budget

theorem Gain.weaken {x : ℕ} {W : ℕ → ℚ} {A B : ℚ}
    (p : Gain x W A) (hle : A ≤ B) : Gain x W B := by
  obtain ⟨a,b,y,r,h1,h2,hb⟩ := p
  exact ⟨a,b,y,r,h1,h2,hb.trans hle⟩

/-- Precisely k halvings in the lifted loop, then the extra one. -/
theorem paid_loop {x a b y : ℕ} {W : ℕ → ℚ} {C d : ℚ} (h : Local x W C)
    (hy : 0 < y) (hd : 1 ≤ d) (hd' : d ≤ 5/2)
    (hr : 151/1000 ≤ ratio a b) (he : (x:ℚ)+d = ratio a b * (y+1)) :
    ∃ i j z, Runs y i j z ∧ 52/1000 ≤ ratio i j ∧
      (y:ℚ)+1 = ratio i j * (z+1/2) ∧ W (b+j) ≤ W b + C + 1 := by
  obtain ⟨hs,hl⟩ := Bool.and_eq_true_iff.mp loops_verified
  obtain ⟨k,t,ht,ho⟩ := split_two (y+1) (by omega)
  have lp : Loop y k t := by
    rcases lt_or_ge k 16 with hk|hk
    · exact smallLoops_sound hs ht hk
    · exact largeLoops_sound hl hy ht hk
  obtain ⟨i,z,p,_,hs,hz⟩ := lp
  have heven : z%2 = 0 := by
    have hh : (3^i*t)%2 = 1 := by rw [Nat.mul_mod,three_pow_odd,ho]
    omega
  have pd := Runs.down (Runs.nil (z/2))
  rw [show 2*(z/2) = z by omega] at pd
  have ht' : (y:ℚ)+1 = 2^k*t := by exact_mod_cast ht
  refine ⟨i,k+1,z/2,p.append pd,?_,?_,?_⟩
  · have hr' : ratio i (k+1) = 2 * ratio i k := by
      unfold ratio
      rw [pow_succ']
      ring
    linarith
  · have hz' : (2:ℚ)*(z/2:ℕ)+1 = 3^i*t := by
      exact_mod_cast (show 2*(z/2)+1 = 3^i*t by omega)
    rw [ht',ratio,pow_succ]
    field_simp
    linear_combination -hz'
  · have eq : (x:ℚ)+d = ratio a (b+k)*t := by
      rw [he,ht',ratio,ratio,pow_add]
      ring
    exact (h.step (b+k)).trans (add_le_add_left (h.window a b k t d hd hd' hr eq) 1)

theorem paid_pass {x : ℕ} {W : ℕ → ℚ} {C d A : ℚ} (h : Local x W C)
    (hx : 50000 ≤ x) (hx4 : x%4 = 3)
    (hd : 1 ≤ d) (hd' : d ≤ 5/2) (ready : Retry x W A d) :
    Gain x W (A+C+26001000) ∨
      ∃ d' : ℚ, d+1/256 ≤ d' ∧ d' ≤ 5/2 ∧ Retry x W (A+C+26001000) d' := by
  obtain ⟨a,b,y,p,ha,hr,he,hb⟩ := ready
  have hy := Within.pos (n:=a+b) (x:=x) (y:=y) ⟨a,b,p,le_rfl⟩ (by omega)
  obtain ⟨i,j,z,q,hs,hs',hw⟩ := paid_loop h hy hd hd' hr he
  have low : 1/128 ≤ ratio (a+i) (b+j) := by
    rw [ratio_append]
    linarith [mul_le_mul_of_nonneg_left hs (ratio_pos a b).le]
  have eq : (x:ℚ)+d = ratio (a+i) (b+j) * (z+1/2) := by
    rw [he,hs',ratio_append,mul_assoc]
  obtain ⟨u,v,_,hv,result⟩ := stage localRule hd' 130000 (p.append q) (by omega) low
    (by norm_num;linarith) (by linarith) (by linarith)
  have hcost : ∀ g, g ≤ v+19 → W g ≤ A+C+26001000 := by
    intro g hg
    have hb' := h.toCharge.bound (by omega : g ≤ (b+j)+26000999)
    push_cast at hb'
    linarith
  rcases result with ⟨g,r,hgain,hoff⟩ | ⟨D,t,hD,hD',hu,ht,ht',heq⟩
  · exact .inl ⟨u,v,g,r,hgain,hoff,hcost _ (by omega)⟩
  · obtain ⟨_,ch⟩ := choiceRule x hx4 _ D ht ht' (by linarith) hD'
    obtain ⟨a',b',y',r,_,hb',hh⟩ := ch.lift hx hu ht hD' heq
    rcases hh with ⟨hr',hoff⟩|⟨hcap,ha',hr',he'⟩
    · exact .inl ⟨a',b',y',r,hr',hoff,hcost _ hb'⟩
    · exact .inr ⟨D,hD,hcap,a',b',y',r,ha',hr',he',hcost _ hb'⟩

theorem paid_iterate {x : ℕ} {W : ℕ → ℚ} {C : ℚ} (h : Local x W C)
    (hx : 50000 ≤ x) (hx4 : x%4 = 3)
    (fuel : ℕ) {d A : ℚ} (hd : 1 ≤ d) (hd' : d ≤ 5/2)
    (hf : 5/2 < d + fuel/256) (ready : Retry x W A d) :
    Gain x W (A+fuel*(C+26001000)) := by
  induction fuel generalizing d A with
  | zero => norm_num at hf; linarith
  | succ fuel ih =>
    push_cast at hf ⊢
    rcases paid_pass h hx hx4 hd hd' ready with win | ⟨d',hi,hcap,ready'⟩
    · have hp : 0 ≤ (fuel:ℚ)*(C+26001000) :=
        mul_nonneg (by positivity) (by linarith [h.large])
      exact win.weaken (by linarith)
    · have h' := ih (by linarith : 1 ≤ d') hcap (by linarith) ready'
      exact h'.weaken (by linarith)

theorem paid_gain {x : ℕ} {W : ℕ → ℚ} {C : ℚ} (h : Local x W C) (hx : 50000 ≤ x) :
    Gain x W (W 0 + 11000000000*C) := by
  have hsmall : ∀ b, b ≤ 300 → W b ≤ W 0 + 11000000000*C := by
    intro b hb
    have ht := h.toCharge.bound (by omega : b ≤ 0+300)
    push_cast at ht
    linarith [h.large]
  by_cases hx4 : x%4 = 3
  · rcases localRule x with ⟨a,b,y,p,hb,hr,_,he⟩ | ⟨j,k,d,⟨_,hd,hd',_⟩,ready⟩
    · exact ⟨a,b,y,p,hr,by linarith,hsmall _ (by omega)⟩
    · obtain ⟨a,b,y,p,hb,ha,hr,he⟩ := ready hx
      have hw : W b ≤ W 0 + 300 := by
        have ht := h.toCharge.bound (by omega : b ≤ 0+300)
        exact_mod_cast ht
      have g := paid_iterate h hx hx4 385 hd hd' (by norm_num;linarith)
        (A:=W 0 + 300) ⟨a,b,y,p,ha,hr,he,hw⟩
      exact g.weaken (by push_cast;linarith [h.large])
  by_cases he : x%2 = 0
  · have p := Runs.down (Runs.nil (x/2))
    rw [show 2*(x/2) = x by omega] at p
    refine ⟨0,1,x/2,p,by norm_num [ratio],?_,hsmall _ (by decide)⟩
    have eq : (2:ℚ)*(x/2:ℕ) = x := by exact_mod_cast (show 2*(x/2) = x by omega)
    norm_num [ratio]
    linarith
  · have p := Runs.down (Runs.down (Runs.nil ((3*x+1)/4)))
    have ht : 4*((3*x+1)/4) = 3*x+1 := by omega
    rw [show 2*(2*((3*x+1)/4)) = 3*x+1 by omega] at p
    refine ⟨1,2,_,.up p,by norm_num [ratio],?_,hsmall _ (by decide)⟩
    have eq : (4:ℚ)*((3*x+1)/4:ℕ) = 3*x+1 := by exact_mod_cast ht
    norm_num [ratio]
    linarith

end Bounds.Cost
