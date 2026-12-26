import Bounds.SpeedRecordChain
import Bounds.Backward

/-! Shift the input of a record by a uniformly bounded amount and
reuse the suffix through any later record. The second restart choice
takes the first up of the suffix along with the restart. -/

noncomputable section
namespace Bounds.Speed
open RelaxedCollatz Density

variable {c : ℝ} {x y a b i j m u A B : ℕ}

theorem wait_bounds (A : ℕ) :
    72 ≤ ratio A (waitUp A) ∧ ratio A (waitUp A) ≤ 144 := by
  have hpos : 0 < 72*3^A := by positivity
  have hl : 72*3^A ≤ 2^(waitUp A) := (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
  have hu : 2^(waitUp A) ≤ 144*3^A := by
    unfold waitUp
    rw [pow_succ']
    have := Nat.pow_log_le_self 2 hpos.ne'
    omega
  unfold ratio
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem wait_upper (A : ℕ) : waitUp A ≤ 2*A+7 := by
  have h : 72*3^A < 2^(2*A+7) := by
    rw [pow_add,pow_mul,show (2:ℕ)^2 = 4 by decide,mul_comm (4^A)]
    exact (Nat.mul_lt_mul_of_pos_right (by decide : 72 < 2^7) (by positivity : 0 < 3^A)).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
  exact Nat.log_lt_of_lt_pow (by positivity) h

theorem wait_lower (h : 14 ≤ A) : 12 ≤ waitUp A := by
  have h' : 2^12 ≤ 72*3^A :=
    (by decide : 2^12 ≤ 72*3^14).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))
  exact (Nat.le_log_of_pow_le (by decide : 1<2) h').trans (Nat.le_succ _)

theorem mark_lower (hc : 2 ≤ c) (i a : ℕ) : i+2*a ≤ mark c i a := by
  simpa only [Nat.zero_add,mark,Nat.cast_zero,mul_zero,Nat.ceil_zero,Nat.add_zero] using
    mark_add hc i 0 a

theorem above (p : Runs x a b y) (h : 0 < a) : y%3 ≠ 0 := by
  suffices y%3 = 0 → x%3 = 0 ∧ a = 0 by
    intro hy
    have := this hy
    omega
  clear h
  induction p with
  | nil => simp
  | up _ ih => intro h; have := ih h; omega
  | down _ ih => intro h; have := ih h; omega

theorem rescale (hu : u ≤ a) (hB : B ≤ b) :
    ratio (a-u) B * value x a b = value x u (b-B) := by
  unfold ratio value
  rw [show (3:ℚ)^a=3^(a-u)*3^u by rw [←pow_add,Nat.sub_add_cancel hu],
    show (2:ℚ)^b=2^(b-B)*2^B by rw [←pow_add,Nat.sub_add_cancel hB]]
  field_simp

theorem position (p : Tight x a b y) (hu : u ≤ a)
    (hB : waitUp (a-u) ≤ b) :
    let R := ratio (a-u) (waitUp (a-u))
    let n := 3^u*x/2^(b-waitUp (a-u))
    (n:ℚ) ≤ R*y ∧ R*y < n + 145 := by
  obtain ⟨hl,hh⟩ := p.within
  obtain ⟨h₁,h₂⟩ := floor_bounds x u (b-waitUp (a-u))
  let R := ratio (a-u) (waitUp (a-u))
  have hr : 0 < R := ratio_pos _ _
  have ht : R ≤ 144 := (wait_bounds _).2
  have he : R * value x a b = value x u (b-waitUp (a-u)) := rescale hu hB
  dsimp only
  constructor
  · exact h₁.trans (he ▸ mul_le_mul_of_nonneg_left hl hr.le)
  · change R*y < _
    linarith only [mul_lt_mul_of_pos_left hh hr,he,h₂,ht]

theorem shift_start {n k : ℕ} {t : ℚ}
    (hl : (n:ℚ) ≤ t) (hh : t < n+200) (hk : k ≤ 14) :
    ∃ l h : ℕ, l ≤ 1000 ∧ h ≤ 1000 ∧ (⌊t⌋₊-k) + h = n+l := by
  have h₁ : n ≤ ⌊t⌋₊ := Nat.le_floor hl
  have ht : 0 ≤ t := (Nat.cast_nonneg n).trans hl
  have h₂ : ⌊t⌋₊ < n + 200 := by exact_mod_cast (Nat.floor_le ht).trans_lt hh
  exact ⟨(⌊t⌋₊-k)-n,n-(⌊t⌋₊-k),by omega,by omega,by omega⟩


theorem Chain.join {f w : ℕ → ℕ} (s : Chain c x a m f w) (hc : 2 ≤ c)
    (hi : i < j) (hj : j ≤ m) (hi' : 20 ≤ i) (hu : f i < f (i+1)) (h : u+14 ≤ f i) :
    let b := mark c i (f i) - waitUp (f i-u)
    ∃ z l h : ℕ, l ≤ 1000 ∧ h ≤ 1000 ∧ z+h = (3^u*x/2^b + l) ∧
      best (mark c j (f j) - b) z ≤ f j - u := by
  let A := f i-u
  let B := waitUp A
  have hA : 14 ≤ A := by unfold A; omega
  have hB : B ≤ mark c i (f i) := by
    have := wait_upper (f i-u)
    have := mark_lower hc i (f i)
    unfold B A
    omega
  have p := s.initial i (by omega)
  have hy := above p.runs (by omega)
  obtain ⟨hl,hh⟩ := wait_bounds A
  have hz := position p (u:=u) (by omega) hB
  let n := 3^u*x/2^(mark c i (f i)-B)
  change (n:ℚ) ≤ ratio A B * w i ∧ ratio A B*w i < n+145 at hz
  have hm := s.time hc hi.le
  have hfi := s.mono hi.le
  have hfj := s.mono (show i+1 ≤ j from hi)
  have heq : B+(mark c j (f j)-mark c i (f i)) = mark c j (f j)-(mark c i (f i)-B) := by omega
  dsimp only
  rcases Bounds.restart hA (wait_lower hA) hy hl hh with ⟨k,hk,r⟩|⟨k,hk,r⟩
  · obtain ⟨l,h,hl',hh',he⟩ := shift_start hz.1 (by linarith [hz.2]) hk
    refine ⟨_,l,h,hl',hh',he,?_⟩
    have t := best_le (r.append (s.segment hc hi.le hj))
    rw [heq,show A+(f j-f i)=f j-u by unfold A; omega] at t
    exact t
  · have t₁ : (n:ℚ) ≤ ratio A B * (3*w i+1)/3 := by linarith [hz.1]
    have t₂ : ratio A B * (3*w i+1)/3 < (n:ℚ)+200 := by linarith [hz.2]
    obtain ⟨l,h,hl',hh',he⟩ := shift_start t₁ t₂ hk
    refine ⟨_,l,h,hl',hh',he,?_⟩
    have t := best_le (r.append (s.skip hc hi hj hu))
    rw [heq,show A+1+(f j-f i-1)=f j-u by unfold A; omega] at t
    exact t

end Bounds.Speed
