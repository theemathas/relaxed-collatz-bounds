import Bounds.TradeRoute
import Bounds.DensityPolicy

/-! A typical ordinary window has a small endpoint. Counts in this file
are deterministic, including the test that a window is ordinary. -/

namespace Bounds.Trade
open Density Finset

variable {x a b y e i j u v f l h z : ℕ} {d : Record}

private theorem same {w : ℕ} (p : Trace x a b y e) (q : Trace w u v z f) (hx : x = w)
    (ht : a+b = u+v) (he : e=0) (hf : f=0) : y=z := by
  induction p generalizing w u v z f with
  | nil =>
    cases q with
    | nil => exact hx
    | up => omega
    | down => omega
  | up p ih =>
    cases q with
    | nil => omega
    | up q => exact ih q (by omega) (by omega) (by omega) (by omega)
    | down q => split at he <;> omega
  | down p ih =>
    cases q with
    | nil => omega
    | down q => exact ih q (by omega) (by omega) (by omega) (by omega)
    | up q => split at hf <;> omega

theorem crude (p : Trace x a b y e) : 2^b*y ≤ 3^a*(x+2^b) := by
  induction p with
  | nil => simp
  | @up x a b y e p ih =>
    apply ih.trans
    rw [pow_succ,mul_assoc]
    have : 0 < 2^b := by positivity
    exact Nat.mul_le_mul_left _ (by omega)
  | @down x a b y e p ih =>
    rw [pow_succ',mul_assoc,← Nat.mul_add, mul_left_comm (3^a)]
    exact Nat.mul_le_mul_left _ ih

def small (h : ℕ) := 3*3^(3*h/5)

theorem ordinary_small (p : Trace x (ups h x) h y 0)
    (hr : Oct h x) (hg : ¬ High h (1/5) x) : y < small h := by
  have ha : ups h x ≤ 3*h/5 := by
    unfold High at hg
    push Not at hg
    have hh : 5 * ups h x ≤ 3*h := by
      exact_mod_cast (show 5*(ups h x:ℝ) ≤ 3*h by linarith)
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hx := hr.2
  rw [pow_succ'] at hx
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2^h)
  apply (crude p).trans_lt
  calc
    _ < 3^(3*h/5)*(3*2^h) := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide : 0 < 3) ha)).trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))
    _ = 2^h*small h := by unfold small; ring

theorem Route.mono (r : Route d x a b y e) (hij : i ≤ j) (hj : j ≤ a+b) :
    d.exc i ≤ d.exc j := by
  obtain ⟨_,_,_,_,_,_,_,he⟩ := r.slice i j hij hj
  omega

theorem Route.window (r : Route d x a b y e) (hj : j ≤ a+b)
    (he : d.exc i = d.exc j) (hi : i + 2*h ≤ j)
    (ho : Oct h (d.val i)) (hg : ¬ High h (1/5) (d.val i)) :
    ∃ t ≤ h, i+t+h ≤ a+b ∧ d.val (i+t+h) < small h := by
  obtain ⟨w,p⟩ := ups_trace h (d.val i)
  have hu := ups_le h (d.val i)
  have ht : i+ups h (d.val i)+h ≤ j := by omega
  obtain ⟨u,v,f,q,hq,_,_,hf⟩ := r.slice i _ (by omega) (ht.trans hj)
  have := r.mono ht hj
  have eq := same q p rfl (by omega) (by omega) (by omega)
  exact ⟨_,hu,ht.trans hj,eq ▸ ordinary_small p ho hg⟩

end Bounds.Trade
