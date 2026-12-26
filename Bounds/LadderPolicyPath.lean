import Bounds.LadderPolicyAll
import Bounds.DensityOrdinary

/-!
# Expected physical time and suffix cost for one fixed policy

Take a penalty above the uniform quadratic bound. Comparing two penalty
weights yields a bounded mean suffix cost, without subtracting two
infinite expectations.
-/

noncomputable section
namespace Bounds.Plan
open Real Density Finset Variable
open scoped Classical

def last (R x : ℕ) := tau (halt R x)
def duration (R x : ℕ) := clock R x+last R x

theorem realize (R : ℕ) {x : ℕ} (hx : 0<x) :
    ∃ a b i j e, Trace x a b (halt R x) 0 ∧ a+b=clock R x ∧
      Trace (halt R x) i j 1 e ∧ i+j=last R x := by
  obtain ⟨a,b,p,he⟩ := Resample.ordinary_trace x (clock R x)
  obtain ⟨i,j,q,hf⟩ := steps_runs (tau_attained (p.pos hx))
  obtain ⟨e,q'⟩ := trace_of_runs q
  exact ⟨_,_,_,_,_,p,he,q',hf⟩

def Pays (R : ℕ) := ∀ x, tau x ≤ R*(Nat.log 2 x)^2

theorem pays : ∃ R, 1 ≤ R ∧ Pays R := by
  obtain ⟨K,hK⟩ := quadratic_within
  refine ⟨K+1,by omega,?_⟩
  intro x
  rcases lt_or_ge x 2 with hx|hx
  · have h : tau 1 ≤ 0 := tau_le (by decide) (show Steps 0 1 1 from rfl)
    interval_cases x
    · simp [tau]
    exact h.trans (Nat.zero_le _)
  obtain ⟨a,b,p,hh⟩ := hK x hx
  have hp : 0<x := by omega
  exact (tau_le hp (runs_steps p hp)).trans
    (hh.trans (Nat.mul_le_mul_right _ (Nat.le_succ K)))

theorem compare {R : ℕ} (p : Pays R) (x : ℕ) :
    duration (2*R) x ≤ score (2*R) x ∧
    2*score R x ≤ clock (2*R) x + score (2*R) x ∧
    last (2*R) x + score R x ≤ score (2*R) x := by
  have hh := p (halt (2*R) x)
  have h₁ : score R x ≤ clock (2*R) x + R*(Nat.log 2 (halt (2*R) x))^2 :=
    score_le R _ _
  unfold duration last
  rw [←value]
  constructor
  · linarith only [hh,Nat.zero_le (R*(Nat.log 2 (halt (2*R) x))^2)]
  constructor <;> linarith only [hh,h₁]

def Policy (R : ℕ) (C : ℝ) : Prop :=
  ∀ N : ℕ,
    |(∑ x ∈ range N, (clock R x:ℝ))-N*(rate*log N)| ≤ N*C ∧
    |(∑ x ∈ range N, (duration R x:ℝ))-N*(rate*log N)| ≤ N*C ∧
    (∑ x ∈ range N, (last R x:ℝ)) ≤ N*C

theorem policy (R : ℕ) (hr : 1≤R) (p : Pays R) :
    ∃ C : ℝ, 0<C ∧ Policy (2*R) C := by
  obtain ⟨A,hA,h⟩ := Plan.all R hr
  obtain ⟨B,hB,g⟩ := Plan.all (2*R) (by omega)
  refine ⟨2*A+B,by positivity,?_⟩
  intro N
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h N)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (g N)
  have ht : (∑ x ∈ range N, (duration (2*R) x:ℝ)) ≤ total N (2*R) :=
    sum_le_sum fun x _ => Nat.cast_le.mpr (compare p x).1
  have hc : (∑ x ∈ range N, (clock (2*R) x:ℝ)) ≤ ∑ x ∈ range N, (duration (2*R) x:ℝ) :=
    sum_le_sum fun x _ => Nat.cast_le.mpr (Nat.le_add_right ..)
  have hl : 2*total N R ≤ (∑ x ∈ range N, (clock (2*R) x:ℝ))+total N (2*R) := by
    rw [total,total,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro x _
    exact_mod_cast (compare p x).2.1
  have hs : (∑ x ∈ range N, (last (2*R) x:ℝ))+total N R ≤ total N (2*R) := by
    rw [total,←sum_add_distrib]
    apply sum_le_sum
    intro x _
    exact_mod_cast (compare p x).2.2
  have hh : 0 ≤ N*A := by positivity
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,?_⟩ <;>
    linarith only [h₁,h₂,h₃,h₄,ht,hc,hl,hs,hh]

theorem mean : ∃ R C, 0<R ∧ 0<C ∧ Policy R C := by
  obtain ⟨R,hr,p⟩ := pays
  obtain ⟨C,hc,h⟩ := policy R hr p
  exact ⟨_,_,by omega,hc,h⟩

#print axioms mean
end Bounds.Plan
