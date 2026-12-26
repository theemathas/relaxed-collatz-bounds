import Bounds.Length
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr

/-! Paths with an exact count of even-input ups, and an affine
estimate on a prefix at a record gain. -/

noncomputable section
namespace Bounds.Density
open RelaxedCollatz Real

/-- A path from x to y using a ups and b halvings, with exactly
e of the ups applied to even inputs. -/
inductive Trace : ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | nil (x : ℕ) : Trace x 0 0 x 0
  | up {x a b y e : ℕ} : Trace (3*x+1) a b y e →
      Trace x (a+1) b y (e + if x%2 = 0 then 1 else 0)
  | down {x a b y e : ℕ} : Trace x a b y e → Trace (2*x) a (b+1) y e

theorem Trace.runs {x a b y e : ℕ} (p : Trace x a b y e) : Runs x a b y := by
  induction p with
  | nil => exact .nil _
  | up _ ih => exact .up ih
  | down _ ih => exact .down ih

theorem Trace.pos {x a b y e : ℕ} (p : Trace x a b y e) (hx : 0 < x) : 0 < y :=
  Within.pos (n := a+b) ⟨_,_,p.runs,le_rfl⟩ hx

theorem Trace.steps {x a b y e : ℕ} (p : Trace x a b y e) (hx : 0 < x) :
    Steps (a+b) x y := runs_steps p.runs hx

theorem Trace.append {x a b y e z u v f : ℕ}
    (p : Trace x a b y e) (q : Trace y u v z f) :
    Trace x (a+u) (b+v) z (e+f) := by
  induction p with
  | nil => simpa using q
  | up _ ih =>
    rw [Nat.succ_add, Nat.add_right_comm]
    exact .up (ih q)
  | down _ ih =>
    rw [Nat.succ_add]
    exact .down (ih q)

theorem Trace.exceptions {x a b y e : ℕ} (p : Trace x a b y e) : e ≤ a := by
  induction p with
  | nil => exact le_rfl
  | up _ ih => split <;> omega
  | down _ ih => exact ih

theorem trace_of_runs {x a b y : ℕ} (p : Runs x a b y) :
    ∃ e, Trace x a b y e := by
  induction p with
  | nil => exact ⟨0,.nil _⟩
  | up _ ih =>
    obtain ⟨_,q⟩ := ih
    exact ⟨_,.up q⟩
  | down _ ih =>
    obtain ⟨_,q⟩ := ih
    exact ⟨_,.down q⟩

/-- The multiplicative part of the affine map associated to a path. -/
def slope (a b : ℕ) : ℝ := 3^a / 2^b

theorem slope_pos (a b : ℕ) : 0 < slope a b := by
  unfold slope
  positivity

@[simp] theorem slope_zero : slope 0 0 = 1 := by simp [slope]

theorem slope_add (a b i j : ℕ) :
    slope (a+i) (b+j) = slope a b * slope i j := by
  rw [slope, slope, slope, pow_add, pow_add, div_mul_div_comm]

theorem slope_up (a b : ℕ) : slope (a+1) b = 3 * slope a b := by
  rw [slope,slope,pow_succ',mul_div_assoc]

theorem slope_down (a b : ℕ) : slope a (b+1) = slope a b / 2 := by
  rw [slope,slope,pow_succ,div_div]

theorem slope_log (a b : ℕ) :
    log (slope a b) = a*log 3 - b*log 2 := by
  rw [slope,log_div (by positivity) (by positivity),log_pow,log_pow]

theorem slope_floor (a b : ℕ) : 1 ≤ slope a b * 2^b := by
  rw [slope,div_mul_cancel₀ _ (by positivity)]
  exact one_le_pow₀ (by norm_num)

theorem Trace.lower {x a b y e : ℕ} (p : Trace x a b y e) :
    slope a b * x ≤ y := by
  induction p with
  | nil => simp
  | @up x a b y e p ih =>
    rw [slope_up]
    push_cast at ih
    linarith [slope_pos a b]
  | down _ ih =>
    rw [slope_down]
    push_cast
    linarith

/-- A prefix at a record gain has offset at most its up count.
The stated bound is all we need from the record property. -/
structure Mark (x a b y e : ℕ) : Prop where
  path : Trace x a b y e
  contract : slope a b ≤ 1
  upper : (y : ℝ) ≤ slope a b * x + a

theorem Mark.nil (x : ℕ) : Mark x 0 0 x 0 :=
  ⟨.nil _,by simp,by simp⟩

theorem Mark.append {x a b y e z i j f : ℕ}
    (p : Mark x a b y e) (q : Mark y i j z f) :
    Mark x (a+i) (b+j) z (e+f) := by
  constructor
  · exact p.path.append q.path
  · rw [slope_add]
    exact mul_le_one₀ p.contract (slope_pos i j).le q.contract
  rw [slope_add]
  push_cast
  linarith only [q.upper, mul_le_mul_of_nonneg_left p.upper (slope_pos i j).le,
    mul_le_mul_of_nonneg_right q.contract (Nat.cast_nonneg (α := ℝ) a)]

theorem Mark.up {x a b y e : ℕ} (p : Mark (3*x+1) a b y e)
    (h : slope (a+1) b ≤ 1) : Mark x (a+1) b y (e + if x%2 = 0 then 1 else 0) := by
  refine ⟨.up p.path,h,?_⟩
  have t := p.upper
  rw [slope_up]
  push_cast at t ⊢
  linarith only [p.contract,t]

theorem Mark.down {x a b y e : ℕ} (p : Mark x a b y e) :
    Mark (2*x) a (b+1) y e := by
  refine ⟨.down p.path,?_,?_⟩ <;> rw [slope_down]
  · linarith [p.contract]
  push_cast
  linarith [p.upper]

theorem Trace.mark {x a b y e : ℕ} (p : Trace x a b y e) :
    ∃ i j z f, Mark x i j z f ∧ i ≤ a ∧ j ≤ b ∧ f ≤ e ∧ slope i j ≤ slope a b := by
  induction p with
  | nil x => exact ⟨0,0,x,0,.nil _,le_rfl,le_rfl,le_rfl,le_rfl⟩
  | @up x a b y e p ih =>
    obtain ⟨i,j,z,f,w,hi,hj,hf,hr⟩ := ih
    by_cases h : slope (i+1) j ≤ 1
    · refine ⟨_,_,_,_,w.up h,by omega,hj,by omega,?_⟩
      rw [slope_up,slope_up]
      exact mul_le_mul_of_nonneg_left hr (by norm_num)
    refine ⟨_,_,_,_,.nil _,by omega,by omega,by omega,?_⟩
    rw [slope_zero,slope_up]
    rw [slope_up] at h
    linarith
  | @down x a b y e p ih =>
    obtain ⟨i,j,z,f,w,hi,hj,hf,hr⟩ := ih
    refine ⟨_,_,_,_,w.down,hi,by omega,hf,?_⟩
    rw [slope_down,slope_down]
    linarith

end Bounds.Density
