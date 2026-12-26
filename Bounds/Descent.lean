import Bounds.Rules

namespace Bounds
open RelaxedCollatz

/-- Append local words until a gain or another shadow appears. The two
invariants encode the initial offset loss r₀/2 using only r and r₀ ≥ 1/128.
Each recursive call gains at least 1/128000 in the running ratio. -/
theorem stage (localRule : LocalRule) {x : ℕ}
    {d : ℚ} (hd' : d ≤ 5/2)
    (fuel : ℕ) {a b y : ℕ} (p : Runs x a b y) (ha : 12 ≤ a)
    (hl : 1/128 ≤ ratio a b)
    (hf : 1001/1000 ≤ ratio a b + fuel/128000)
    (h1 : (x:ℚ)+d-ratio a b/2 ≤ ratio a b*y)
    (h2 : ratio a b*y ≤ (x:ℚ)+d+3*ratio a b-7/256) :
    ∃ i h : ℕ, i+h ≤ a+b + 200*fuel + 207 ∧ h ≤ b + 200*fuel + 207 ∧
      ((∃ z, Runs x i h z ∧ 1001/1000 ≤ ratio i h ∧
          ratio i h*z ≤ (x:ℚ)+8+3*ratio i h) ∨
        (∃ (d' : ℚ) (w : ℕ), d+1/256 ≤ d' ∧ d' ≤ 8 ∧ 12 ≤ i ∧
          1 ≤ ratio i h ∧ ratio i h ≤ 2 ∧ (x:ℚ)+d' = ratio i h * 2^19 * w)) := by
  induction fuel generalizing a b y with
  | zero =>
    simp only [Nat.cast_zero,zero_div,add_zero] at hf
    exact ⟨a,b,by omega,by omega,.inl ⟨y,p,hf,by linarith⟩⟩
  | succ fuel ih =>
    by_cases hg : 1001/1000 ≤ ratio a b
    · exact ⟨a,b,by omega,by omega,.inl ⟨y,p,hg,by linarith⟩⟩
    have hr := ratio_pos a b
    rcases localRule y with ⟨i,j,z,q,hq,hs,he,he'⟩ | ⟨i,j,e,⟨hi,he,he',hs,w,hw⟩,_⟩
    · have gain : ratio a b + 1/128000 ≤ ratio (a+i) (b+j) := by
        rw [ratio_append]
        linarith [mul_le_mul_of_nonneg_left hs hr.le]
      have low : 1/128 ≤ ratio (a+i) (b+j) := by linarith
      have fg : 1001/1000 ≤ ratio (a+i) (b+j) + fuel/128000 := by
        push_cast at hf
        linarith
      have L : (x:ℚ)+d-ratio (a+i) (b+j)/2 ≤ ratio (a+i) (b+j)*z := by
        rw [ratio_append] at gain ⊢
        linarith [mul_le_mul_of_nonneg_left he hr.le]
      have U : ratio (a+i) (b+j)*z ≤ (x:ℚ)+d+3*ratio (a+i) (b+j)-7/256 := by
        rw [ratio_append]
        linarith [mul_le_mul_of_nonneg_left he' hr.le]
      obtain ⟨I,H,hi,hj,hout⟩ := ih (p.append q) (by omega) low fg L U
      exact ⟨I,H,by omega,by omega,hout⟩
    · let d' := ratio a b * (y+e) - x
      have progress : d+1/256 ≤ d' := by
        unfold d'
        linarith [mul_le_mul_of_nonneg_left he hr.le]
      have cap : d' ≤ 8 := by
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
      exact ⟨a+i,h,by omega,by omega,.inr ⟨d',W,progress,cap,by omega,ht,ht',eq'⟩⟩

theorem continue_path (localRule : LocalRule) (replaceRule : ReplaceRule)
    {x : ℕ} (hx : 50000 ≤ x) (hx4 : x%4 = 3)
    {d : ℚ} (hd : 1 ≤ d) (hd' : d ≤ 5/2)
    (fuel : ℕ) {a b y : ℕ} (p : Runs x a b y) (ha : 12 ≤ a)
    (hl : 1/128 ≤ ratio a b)
    (hf : 1001/1000 ≤ ratio a b + fuel/128000)
    (h1 : (x:ℚ)+d-ratio a b/2 ≤ ratio a b*y)
    (h2 : ratio a b*y ≤ (x:ℚ)+d+3*ratio a b-7/256) :
    ∃ d' : ℚ, d+1/256 ≤ d' ∧ Outcome x (a+b + 200*fuel + 307) d' := by
  obtain ⟨i,h,hi,_,result⟩ := stage localRule hd' fuel p ha hl hf h1 h2
  rcases result with ⟨z,g,hr,he⟩ | ⟨d',w,hp,cap,h12,ht,ht',eq⟩
  · exact ⟨d+1/256,le_rfl,.inl (finish hx g (by omega) hr he)⟩
  · have out := replaceRule x i h w d' hx hx4 h12 ht ht' (by linarith) cap eq
    exact ⟨d',hp,out.weaken (by omega)⟩

/-- Bound the loop cost using the input at the start of this decrease. -/
theorem log_bound {x y : ℕ} {r d : ℚ} (hx : 50000 ≤ x) (hd : d ≤ 5/2)
    (hr : 151/1000 ≤ r) (he : (x:ℚ)+d = r*(y+1)) :
    Nat.log 2 (y+1) ≤ Nat.log 2 x + 4 := by
  have hx' : (50000:ℚ) ≤ x := by exact_mod_cast hx
  have hy' : (0:ℚ) ≤ y := by positivity
  have h : (y:ℚ)+1 ≤ 16*x := by
    linarith [mul_le_mul_of_nonneg_right hr (by linarith : (0:ℚ) ≤ y+1)]
  have h' : y+1 ≤ 16*x := by exact_mod_cast h
  have ht := Nat.lt_pow_succ_log_self (by decide : 1<2) x
  apply Nat.le_of_lt_succ
  apply Nat.log_lt_of_lt_pow (by omega)
  rw [show (Nat.log 2 x + 4).succ = 4 + (Nat.log 2 x).succ by omega,pow_add]
  omega

/-- One pass through a loop and the local alternative. The new path
need not share any prefix with the original one. -/
theorem pass (localRule : LocalRule) (loopRule : LoopRule) (replaceRule : ReplaceRule)
    {x n : ℕ} (hx : 50000 ≤ x) (hx4 : x%4 = 3)
    {d : ℚ} (hd : 1 ≤ d) (hd' : d ≤ 5/2) (ready : Ready x n d) :
    ∃ d' : ℚ, d+1/256 ≤ d' ∧ Outcome x (n + (2*Nat.log 2 x + 26001000)) d' := by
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
  obtain ⟨d',hi,out⟩ := continue_path localRule replaceRule hx hx4 hd hd'
    130000 (p.append q) (by omega) low (by norm_num; linarith) (by linarith) (by linarith)
  exact ⟨d',hi,out.weaken (by omega)⟩

/-- The d-coordinate can advance only a bounded number of times, even
though counts in the replacement are cumulative. -/
theorem iterate (localRule : LocalRule) (loopRule : LoopRule) (replaceRule : ReplaceRule)
    {x : ℕ} (hx : 50000 ≤ x) (hx4 : x%4 = 3)
    (fuel : ℕ) {n : ℕ} {d : ℚ} (hd : 1 ≤ d)
    (hf : 5/2 < d + fuel/256) (out : Outcome x n d) :
    Descent x (n + fuel * (2*Nat.log 2 x + 26001000)) := by
  induction fuel generalizing n d with
  | zero =>
    simp only [Nat.cast_zero,zero_div,add_zero] at hf
    exact (out.resolve_right (fun h => hf.not_ge h.1)).weaken (by omega)
  | succ fuel ih =>
    rcases out with out | ⟨hd',ready⟩
    · exact out.weaken (by omega)
    obtain ⟨d',hi,out'⟩ := pass localRule loopRule replaceRule hx hx4 hd hd' ready
    push_cast at hf
    have res := ih (d:=d') (by linarith) (by linarith) out'
    rw [Nat.succ_mul]
    exact res.weaken (by omega)

theorem easy {x : ℕ} (hx : 50000 ≤ x) (h : x%4 ≠ 3) : Descent x 3 := by
  by_cases he : x%2 = 0
  · have p := Runs.down (Runs.nil (x/2))
    rw [show 2*(x/2) = x by omega] at p
    exact ⟨x/2,⟨0,1,p,by decide⟩,by omega⟩
  · have p := Runs.down (Runs.down (Runs.nil ((3*x+1)/4)))
    rw [show 2*(2*((3*x+1)/4)) = 3*x+1 by omega] at p
    exact ⟨(3*x+1)/4,⟨1,2,.up p,by decide⟩,by omega⟩

/-- The explicit constant is conservative. All U and D steps are counted. -/
theorem descent_of_rules (localRule : LocalRule) (loopRule : LoopRule)
    (replaceRule : ReplaceRule) (x : ℕ) (hx : 50000 ≤ x) :
    Descent x (11000000000 * Nat.log 2 x) := by
  have hl : 0 < Nat.log 2 x := Nat.log_pos (by decide) (by omega)
  by_cases h : x%4 = 3
  · rcases localRule x with ⟨a,b,y,p,hb,hr,_,he⟩ | ⟨j,k,d,⟨_,hd,hd',_⟩,ready⟩
    · exact finish hx p (by omega) hr (by linarith)
    have result := iterate localRule loopRule replaceRule hx h 385 (n:=300) hd
      (by norm_num; linarith) (.inr ⟨hd',ready hx⟩)
    exact result.weaken (by omega)
  · exact (easy hx h).weaken (by omega)

theorem quadratic_of_rules (localRule : LocalRule) (loopRule : LoopRule)
    (replaceRule : ReplaceRule) :
    ∃ C : ℕ, ∀ x : ℕ, 2 ≤ x →
      ∃ a b : ℕ, Runs x a b 1 ∧ a+b ≤ C * (Nat.log 2 x)^2 :=
  quadratic_of_descent (descent_of_rules localRule loopRule replaceRule)

end Bounds
