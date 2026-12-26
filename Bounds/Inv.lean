import Bounds.Rules

/-! A ternary alternative and the iteration in research/reverse/proof.md.
The witness x is always a natural number and the actual path goes from x
to y. The inverse argument constructs the same path from right to left. -/

namespace Bounds.Inverse
open RelaxedCollatz

def limit : ℕ := 2^201

def Dec (y n : ℕ) : Prop :=
  ∃ x, x%3 ≠ 0 ∧ Within x y n ∧ 1000*x ≤ 999*y

theorem Dec.weaken {y n m : ℕ} (p : Dec y n) (h : n ≤ m) : Dec y m := by
  obtain ⟨x,hx,hp,hc⟩ := p
  exact ⟨x,hx,hp.weaken h,hc⟩

/-- Dyadic displacement with excess ternary precision. The denominator
clearing and divisibility conditions are combined in the equality. -/
def Near (y s : ℕ) (d cap : ℚ) : Prop :=
  ∃ k w : ℕ, ratio k s ≤ cap/531441 ∧ ratio k s * (y-d) = w

def Short (y : ℕ) : Prop :=
  ∃ a b x, x%3 ≠ 0 ∧ Runs x a b y ∧ a+b ≤ 200 ∧ ratio a b ≤ 999/1000 ∧
    (x:ℚ) ≤ ratio a b * y ∧ ratio a b*y - x ≤ 12/5*(1-ratio a b)

def Local : Prop :=
  ∀ y : ℕ, limit ≤ 2*y → y%3 ≠ 0 →
    Short y ∨ ∃ s e, s ≤ 200 ∧ 1/2 ≤ e ∧ e ≤ 5/2 ∧ Near y s e 1

def Switch (y n : ℕ) (d : ℚ) : Prop :=
  ∃ a b x, x%3 ≠ 0 ∧ Runs x a b y ∧ a+b ≤ n ∧ ratio a b ≤ 4 ∧
    ratio a b*d ≤ 2 ∧ ratio a b * (y-d) = x

def cost (y s : ℕ) := 10*(s + Nat.log 2 y + 10)

def Replace : Prop :=
  ∀ y s d, limit ≤ y → y%3 ≠ 0 → 1/2 ≤ d → d ≤ 481/100 → Near y s d 4 →
    Dec y (cost y s) ∨ (d ≤ 5/2 ∧ Switch y (cost y s) d)

theorem finish {y a b x : ℕ} {d : ℚ} (hd : 0 ≤ d)
    (hx : x%3 ≠ 0) (p : Runs x a b y)
    (hr : ratio a b ≤ 999/1000) (he : (x:ℚ) ≤ ratio a b * (y-d)) :
    Dec y (a+b) := by
  refine ⟨x,hx,⟨a,b,p,le_rfl⟩,?_⟩
  suffices (1000:ℚ)*x ≤ 999*y by exact_mod_cast this
  linarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℚ) y),
    mul_nonneg (ratio_pos a b).le hd]

/-- The transported offset satisfies R*d+E ≤ 2.4−R/10.
This affine inequality is preserved by the local contraction. -/
theorem stage (loc : Local) {y : ℕ} (hy : limit ≤ y)
    {d : ℚ} (hd : 1/2 ≤ d) (fuel : ℕ)
    {x a b : ℕ} (hx : x%3 ≠ 0) (p : Runs x a b y)
    (hr : ratio a b ≤ 4)
    (hf : ratio a b ≤ 999/1000 + fuel/2000)
    (hl : ratio a b * y - x ≤ 12/5 - ratio a b/10)
    (hu : (x:ℚ) ≤ ratio a b * (y-d)) :
    Dec y (a+b + 200*fuel) ∨
      ∃ s e, s ≤ a+b + 200*fuel + 200 ∧ d+1/8 ≤ e ∧ e ≤ 481/100 ∧ Near y s e 4 := by
  induction fuel generalizing x a b with
  | zero =>
    simp only [Nat.cast_zero,zero_div,add_zero] at hf
    exact .inl ((finish (by linarith) hx p hf hu).weaken (by omega))
  | succ fuel ih =>
    by_cases h : ratio a b ≤ 999/1000
    · exact .inl ((finish (by linarith) hx p h hu).weaken (by omega))
    have hpos := ratio_pos a b
    have hs : limit ≤ 2*x := by
      have hl' : (20:ℚ) ≤ limit := by norm_num [limit]
      have hy' : (limit:ℚ) ≤ y := by exact_mod_cast hy
      suffices (limit:ℚ) ≤ 2*x by exact_mod_cast this
      linarith [mul_le_mul_of_nonneg_right (le_of_not_ge h) (Nat.cast_nonneg (α:=ℚ) y)]
    rcases loc x hs hx with ⟨i,j,z,hz,q,hc,hr',hu',hl'⟩ | ⟨s,e,hc,he,he',k,w,hk,hw⟩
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
      push_cast at hf
      rcases ih hz (q.append p) (by linarith) (by linarith) hl'' hu'' with
        h' | ⟨s,e,h',rest⟩
      · exact .inl (h'.weaken (by omega))
      · exact .inr ⟨s,e,by omega,rest⟩
    · let d' := (y:ℚ) - (x-e)/ratio a b
      have heq : ratio a b * (y-d') = x-e := by unfold d'; field_simp; ring
      have lower : d+1/8 ≤ d' := by
        apply le_of_mul_le_mul_left _ hpos
        linarith
      have upper : d' ≤ 481/100 := by
        apply le_of_mul_le_mul_left _ hpos
        linarith
      refine .inr ⟨b+s,d',by omega,lower,upper,k+a,w,?_,?_⟩
      · rw [Nat.add_comm b,ratio_append]
        linarith [mul_le_mul_of_nonneg_right hk hpos.le]
      · rw [Nat.add_comm b,ratio_append,mul_assoc,heq,hw]


theorem iterate (loc : Local) (rep : Replace) (fuel : ℕ) :
    ∃ K : ℕ, ∀ y s d, limit ≤ y → y%3 ≠ 0 → 1/2 ≤ d → d ≤ 481/100 →
      Near y s d 4 → 5/2 < d + fuel/8 →
      Dec y (K*(s+Nat.log 2 y + 1)) := by
  induction fuel with
  | zero =>
    refine ⟨100,?_⟩
    intro y s d hy hy' hd hd' h hn
    simp only [Nat.cast_zero,zero_div,add_zero] at hn
    exact ((rep y s d hy hy' hd hd' h).resolve_right (fun h => hn.not_ge h.1)).weaken
      (by unfold cost; omega)
  | succ n ih =>
    obtain ⟨K,hK⟩ := ih
    refine ⟨2000000+K*2000000,?_⟩
    intro y s d hy hy' hd hd' h hn
    have hb : cost y s + 200*8000 ≤ (2000000+K*2000000)*(s+Nat.log 2 y + 1) := by
      rw [Nat.add_mul]
      unfold cost
      omega
    rcases rep y s d hy hy' hd hd' h with h|⟨_,a,b,x,hx,p,hc,hr,he,eq⟩
    · exact h.weaken (by omega)
    rcases stage loc hy hd 8000 hx p hr (by norm_num; linarith)
      (by linarith) (by linarith) with hg | ⟨s',e,hc',he',cap,h'⟩
    · exact hg.weaken (by omega)
    push_cast at hn
    apply (hK y s' e hy hy' (by linarith) cap h' (by linarith)).weaken
    rw [Nat.add_mul, Nat.mul_assoc K]
    exact le_trans (Nat.mul_le_mul_left K (by unfold cost at hc; omega)) (Nat.le_add_left _ _)

theorem descent (loc : Local) (rep : Replace) :
    ∃ K : ℕ, ∀ y, limit ≤ y → y%3 ≠ 0 → Dec y (K*Nat.log 2 y) := by
  obtain ⟨K,hK⟩ := iterate loc rep 17
  refine ⟨200+K*202,?_⟩
  intro y hy hu
  have hlog : 1 ≤ Nat.log 2 y := Nat.log_pos (by decide) (by unfold limit at hy; omega)
  rcases loc y (by omega) hu with ⟨a,b,x,hx,p,hc,hr,he,_⟩ | ⟨s,d,hc,hl,hh,k,w,hk,hw⟩
  · apply (finish (d:=0) le_rfl hx p hr (by simpa using he)).weaken
    rw [Nat.add_mul]
    omega
  · apply (hK y s d hy hu hl (by linarith) ⟨k,w,by linarith,hw⟩
      (by norm_num; linarith)).weaken
    rw [Nat.add_mul,Nat.mul_assoc K]
    exact le_trans (Nat.mul_le_mul_left K (by omega)) (Nat.le_add_left _ _)

end Bounds.Inverse
