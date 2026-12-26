import Bounds.DensityTrace
import Bounds.InvQuad
import Bounds.Saving

/-! Simultaneous comparison of four path objectives, with the exception
count constrained separately. The fourth objective is the signed charge
2a-b. An exception produces a strict gap from the factor 4 bound, even on
paths that repeatedly visit 1. -/

namespace Bounds.Trade
open RelaxedCollatz Density

variable {x a b y e z u v f i j k : ℕ}

/-- No replacement can weakly decrease ups, downs, exceptions and charge
while strictly shortening the word. The definition depends only on counts. -/
def Efficient (x a b y e : ℕ) : Prop :=
  ∀ i j k, Trace x i j y k → k ≤ e → i ≤ a → j ≤ b → 2*i+b ≤ 2*a+j → a+b ≤ i+j

theorem part (p : Trace x u v y f) (h : Efficient x (u+a) (v+b) z (f+e)) :
    Efficient y a b z e := by
  intro i j k q hk hi hj hh
  have := h _ _ _ (p.append q) (by omega) (by omega) (by omega) (by omega)
  omega

theorem front (p : Trace y u v z f) (h : Efficient x (a+u) (b+v) z (e+f)) :
    Efficient x a b y e := by
  intro i j k q hk hi hj hh
  have := h _ _ _ (q.append p) (by omega) (by omega) (by omega) (by omega)
  omega

/-- Integer form of the growth penalty from an even-input up. -/
theorem penalty (p : Trace x a b y e) (hx : 0 < x) :
    2^(8*b+e) * y^8 ≤ 2^(16*a) * x^8 := by
  induction p with
  | nil => simp
  | @down x a b y e p ih =>
    rw [show 8*(b+1)+e=8+(8*b+e) by omega,pow_add,mul_assoc,mul_pow]
    rw [mul_left_comm (2^(16*a))]
    exact Nat.mul_le_mul_left _ (ih (by omega))
  | @up x a b y e p ih =>
    let d := if x%2=0 then 1 else 0
    have h : 2^d * (3*x+1)^8 ≤ 2^16 * x^8 := by
      by_cases he : x%2=0
      · rw [show d=1 from if_pos he]
        apply le_of_mul_le_mul_left _ (by decide : 0 < 2^8)
        calc
          _ = 2^1 * (2*(3*x+1))^8 := by ring
          _ ≤ 2^1 * (7*x)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 8)
          _ = (2^1 * 7^8) * x^8 := by ring
          _ ≤ (2^8 * 2^16) * x^8 := Nat.mul_le_mul_right _ (by decide)
          _ = _ := by ring
      rw [show d=0 from if_neg he,pow_zero,one_mul,show (2:ℕ)^16=4^8 by decide,←mul_pow]
      exact Nat.pow_le_pow_left (by omega) 8
    change 2^(8*b+(e+d)) * y^8 ≤ _
    rw [← add_assoc,pow_add,mul_comm _ (2^d),mul_assoc,
      show 16*(a+1)=16*a+16 by omega,pow_add (2:ℕ) (16*a),mul_assoc]
    apply (Nat.mul_le_mul_left _ (ih (by omega))).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ h

theorem closed (p : Trace x a b x e) (hx : 0 < x) : b ≤ 2*a := by
  have h := le_of_mul_le_mul_right (penalty p hx) (by positivity)
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  omega

theorem simple (p : Trace x a b x e) (hx : 0 < x)
    (h : Efficient x a b x e) : a+b=0 := by
  have := h 0 0 0 (.nil x) (by omega) (by omega) (by omega) (by have := closed p hx; omega)
  omega

theorem low (p : Trace x a b y e) : 2^a*x ≤ 2^b*y := by
  induction p with
  | nil => simp
  | up p ih =>
    rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ (by omega)).trans ih
  | down p ih =>
    rw [pow_succ,mul_left_comm (2^_),mul_assoc (2^_) 2,mul_left_comm (2^_) 2]
    exact Nat.mul_le_mul_left 2 ih

theorem counts (p : Trace x a b y e) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≤ 2*y) (hyx : y ≤ 2*x) : a ≤ b+1 ∧ 8*b+e ≤ 16*a+8 := by
  constructor
  · apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    apply le_of_mul_le_mul_right _ hx
    rw [pow_succ,mul_assoc]
    exact (low p).trans (Nat.mul_le_mul_left _ hyx)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply le_of_mul_le_mul_right _ (by positivity : 0 < y^8)
  rw [pow_add (2:ℕ) (16*a),mul_assoc _ (2^8),←mul_pow]
  exact (penalty p hx).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxy 8))


theorem divisible (p : Trace x a b y e) (hy : y%3 = 0) : x%3 = 0 ∧ a = 0 := by
  induction p with
  | nil => exact ⟨hy,rfl⟩
  | up p ih => have := ih hy; omega
  | down p ih => have := ih hy; omega

def Oct (h x : ℕ) : Prop := 2^h ≤ x ∧ x < 2^(h+1)

theorem Oct.pos {h : ℕ} (hx : Oct h x) : 0 < x := lt_of_lt_of_le (by positivity) hx.1

theorem Oct.log_eq {h : ℕ} (hx : Oct h x) : Nat.log 2 x = h := by
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) hx.1
  have := Nat.log_lt_of_lt_pow hx.pos.ne' hx.2
  omega

/-- Same-scale replacements that can be used if a segment spends too
many exceptions. This property is independent of any chosen cap. -/
def LocalBudget (K : ℕ) : Prop :=
  ∀ {h x a b y e}, Oct h x → Oct h y → Trace x a b y e → Efficient x a b y e →
    e ≤ K*(h+1)^2

theorem local_of_pairs {C : ℕ} (short : ∀ h x y, Oct h x → Oct h y → y%3 ≠ 0 →
    ∃ i j k, Trace x i j y k ∧ i+j ≤ C*h^2) : LocalBudget (16*C+8) := by
  intro h x a b y e hx hy p opt
  have he := p.exceptions
  by_cases hu : y%3=0
  · have := divisible p hu; omega
  obtain ⟨i,j,k,q,ht⟩ := short h x y hx hy hu
  have hk := q.exceptions
  have xle := hx.2
  have yle := hy.2
  rw [pow_succ'] at xle yle
  obtain ⟨h₁,h₂⟩ := counts p hx.pos hy.pos (by have := hy.1;omega) (by have := hx.1;omega)
  have hc := Nat.mul_le_mul_left C (Nat.pow_le_pow_left ((show h ≤ h+1 by omega)) 2)
  rw [Nat.add_mul,Nat.mul_assoc]
  have hsq : 1 ≤ (h+1)^2 := Nat.succ_le_of_lt (by positivity)
  by_contra! h
  have := opt i j k q (by omega) (by omega) (by omega) (by omega)
  omega

theorem local_budget : ∃ K, LocalBudget K := by
  obtain ⟨C,hC⟩ := Saving.tau_base
  obtain ⟨D,hD⟩ := Inverse.quadratic
  refine ⟨_,local_of_pairs (C:=C+D) ?_⟩
  intro h x y hx hy hu
  obtain ⟨a,b,p,hab⟩ := steps_runs (tau_attained hx.pos)
  obtain ⟨i,j,q,hij⟩ := hD y hu
  obtain ⟨e,t⟩ := trace_of_runs (p.append q)
  refine ⟨_,_,_,t,?_⟩
  have hh := hC x hx.pos
  rw [hx.log_eq] at hh
  rw [hy.log_eq] at hij
  rw [Nat.add_mul]
  omega

end Bounds.Trade
