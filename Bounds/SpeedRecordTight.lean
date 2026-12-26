import Bounds.SpeedRecord

/-! A first upward crossing of b − ⌈ca⌉ has at least two halvings
per up on every suffix. This gives a strict unit error bound. -/

noncomputable section
namespace Bounds.Speed
open RelaxedCollatz

inductive Tight : ℕ → ℕ → ℕ → ℕ → Prop
  | nil (x : ℕ) : Tight x 0 0 x
  | up {x y a b : ℕ} : Tight (3*x+1) a b y → 2*(a+1) ≤ b → Tight x (a+1) b y
  | down {x y a b : ℕ} : Tight x a b y → Tight (2*x) a (b+1) y

variable {c : ℝ} {x y a b i j k z : ℕ}

theorem Tight.runs (p : Tight x a b y) : Runs x a b y := by
  induction p with
  | nil => exact .nil _
  | up _ _ h => exact .up h
  | down _ h => exact .down h

theorem Tight.count (p : Tight x a b y) : 2*a ≤ b := by
  induction p <;> omega

theorem Tight.append (p : Tight x a b y) (q : Tight y i j z) :
    Tight x (a+i) (b+j) z := by
  induction p with
  | nil => simpa using q
  | up p h ih =>
    rw [Nat.succ_add]
    exact .up (ih q) (by have := q.count; omega)
  | down _ ih =>
    rw [Nat.succ_add]
    exact .down (ih q)

def value (x a b : ℕ) : ℚ := 3^a*x/2^b

theorem floor_bounds (x a b : ℕ) :
    ((3^a*x/2^b : ℕ):ℚ) ≤ value x a b ∧ value x a b < ((3^a*x/2^b : ℕ):ℚ)+1 := by
  unfold value
  rw [le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor
  · exact_mod_cast (Nat.div_mul_le_self (3^a*x) (2^b))
  exact_mod_cast (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^b)).mp
    (Nat.lt_succ_self (3^a*x/2^b))

theorem value_le (p : Runs x a b y) : value x a b ≤ y := by
  obtain ⟨d,_,hd⟩ := runs_iff_offset.mp p
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm (y:ℚ)]
  exact_mod_cast (show 3^a*x ≤ 2^b*y by omega)

theorem Tight.bound (p : Tight x a b y) :
    (y:ℚ)+(3/4)^a ≤ value x a b + 1 := by
  induction p with
  | nil => simp [value]
  | @down x y a b p ih =>
    rw [show value (2*x) a (b+1) = value x a b by
      unfold value
      push_cast
      rw [pow_succ]
      field_simp]
    exact ih
  | @up x y a b p h ih =>
    have hx : value (3*x+1) a b = value x (a+1) b + 3^a/2^b := by
      unfold value
      push_cast
      rw [pow_succ]
      ring
    have hs : (3:ℚ)^a/2^b ≤ (3/4)^a/4 := by
      rw [div_pow,div_div,← pow_succ]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [show (4:ℚ) = 2^2 by norm_num,←pow_mul]
      exact pow_le_pow_right₀ (by norm_num) h
    rw [hx] at ih
    rw [pow_succ]
    linarith

theorem Tight.within (p : Tight x a b y) :
    value x a b ≤ y ∧ (y:ℚ) < value x a b + 1 := by
  have hp : 0 < (3/4:ℚ)^a := by positivity
  exact ⟨value_le p.runs,by linarith [p.bound]⟩

theorem Tight.read (p : Tight x a b y) :
    ∃ l : ℕ, l ≤ 1 ∧ y = 3^a*x/2^b + l := by
  obtain ⟨h₁,h₂⟩ := floor_bounds x a b
  have lo : 3^a*x/2^b ≤ y := by exact_mod_cast h₁.trans p.within.1
  have hi : y < 3^a*x/2^b + 2 := by
    exact_mod_cast (show (y:ℚ) < ((3^a*x/2^b : ℕ):ℚ)+2 by linarith [p.within.2])
  exact ⟨y-3^a*x/2^b,by omega,by omega⟩

theorem mark_add (hc : 2 ≤ c) (i a u : ℕ) :
    mark c i a + 2*u ≤ mark c i (a+u) := by
  have he : c*a + ((2*u:ℕ):ℝ) ≤ c*((a+u:ℕ):ℝ) := by
    push_cast
    rw [mul_add]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hc (by positivity)) _
  have h := Nat.ceil_mono he
  rw [Nat.ceil_add_natCast (mul_nonneg (by linarith : 0 ≤ c) (Nat.cast_nonneg a))] at h
  unfold mark
  omega

theorem mark_mono (hc : 2 ≤ c) (hi : i ≤ j) (ha : a ≤ b) :
    mark c i a ≤ mark c j b := by
  have h := mark_add hc i a (b-a)
  rw [Nat.add_sub_of_le ha] at h
  unfold mark at *
  omega

end Bounds.Speed
