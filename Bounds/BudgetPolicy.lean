import Bounds.Budget
import Bounds.PriceExponential

/-! A policy at a fixed horizon can optimize any nonnegative price.
Policies compose on fresh dyadic bits. Their mean counts add and
expectations of products factor exactly. -/

noncomputable section
namespace Bounds.Budget.Policy
open Density RelaxedCollatz Real Finset
open scoped Classical

variable {b c : ℕ}

def single {a y e : ℕ → ℕ} (h : ∀ x, Price.Stable x (a x) b (y x) (e x)) :
    Policy b where
  a x := a (x%2^b)
  e x := e (x%2^b)
  y x := y (x%2^b) + 3^a (x%2^b)*(x/2^b)
  path x := by
    have p := (h (x%2^b)).lift (x/2^b)
    rwa [Nat.mod_add_div] at p
  lift_a x j := by rw [Nat.add_mul_mod_self_left]
  lift_e x j := by rw [Nat.add_mul_mod_self_left]
  lift_y x j := by
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by positivity)]
    ring

theorem optimizing (t : ℝ) (ht : 0 ≤ t) (b : ℕ) :
    ∃ P : Policy b, ∀ x, (P.a x:ℝ)+t*P.e x = Price.A t b x := by
  choose a y e h he using Price.A_run t ht b
  refine ⟨single (fun x => Price.A_stable t ht (h x) (he x)),?_⟩
  intro x
  simp only [single,← he,Price.A_mod t ht]

def zero : Policy 0 where
  a _ := 0
  e _ := 0
  y x := x
  path x := .nil x
  lift_a _ _ := rfl
  lift_e _ _ := rfl
  lift_y _ _ := by simp

def append (P : Policy b) (Q : Policy c) : Policy (b+c) where
  a x := P.a x + Q.a (P.y x)
  e x := P.e x + Q.e (P.y x)
  y x := Q.y (P.y x)
  path x := (P.path x).append (Q.path _)
  lift_a x j := by
    rw [pow_add,mul_assoc,P.lift_a,P.lift_y,mul_left_comm (3^_),Q.lift_a]
  lift_e x j := by
    rw [pow_add,mul_assoc,P.lift_e,P.lift_y,mul_left_comm (3^_),Q.lift_e]
  lift_y x j := by
    rw [pow_add,mul_assoc,P.lift_y,mul_left_comm (3^_),Q.lift_y,pow_add]
    ring

def copies (P : Policy b) : (n : ℕ) → Policy (b*n)
  | 0 => zero
  | n+1 => (copies P n).append P

theorem mod_a (P : Policy b) (x : ℕ) : P.a (x%2^b) = P.a x :=
  by simpa only [Nat.mod_add_div] using (P.lift_a (x%2^b) (x/2^b)).symm

theorem mod_e (P : Policy b) (x : ℕ) : P.e (x%2^b) = P.e x :=
  by simpa only [Nat.mod_add_div] using (P.lift_e (x%2^b) (x/2^b)).symm

theorem avg_output (P : Policy b) (f : ℕ → ℝ) (hf : ∀ x, f (x%2^c) = f x)
    (i : ℕ) : avg c (fun j => f (P.y (i+2^b*j))) = avg c f := by
  simp_rw [P.lift_y]
  apply avg_odd f hf
  rw [three_pow_odd]
  decide

theorem fresh (P : Policy b) {f g : ℕ → ℝ}
    (hf : ∀ i j, f (i+2^b*j) = f i) (hg : ∀ x, g (x%2^c) = g x) :
    avg (b+c) (fun x => f x * g (P.y x)) = avg b f * avg c g := by
  rw [avg_split,←avg_mul']
  congr 1
  funext i
  simp_rw [hf]
  rw [avg_mul,P.avg_output g hg]

theorem add_output (P : Policy b) {f g : ℕ → ℝ}
    (hf : ∀ i j, f (i+2^b*j) = f i) (hg : ∀ x, g (x%2^c) = g x) :
    avg (b+c) (fun x => f x + g (P.y x)) = avg b f + avg c g := by
  have e (k : ℕ) (u v : ℕ → ℝ) :
      avg k (fun x => u x + v x) = avg k u + avg k v := by
    rw [avg,avg,avg,sum_add_distrib,add_div]
  rw [e,avg_split,avg_split]
  simp_rw [hf,avg_const,P.avg_output g hg,avg_const]

theorem append_ups (P : Policy b) (Q : Policy c) :
    (P.append Q).ups = P.ups+Q.ups := by
  simp only [ups,append,Nat.cast_add]
  apply P.add_output (c:=c) (f:=fun x => P.a x) (g:=fun x => Q.a x)
  · intro i j; rw [P.lift_a]
  intro x; rw [Q.mod_a]

theorem append_exc (P : Policy b) (Q : Policy c) :
    (P.append Q).exc = P.exc+Q.exc := by
  simp only [exc,append,Nat.cast_add]
  apply P.add_output (c:=c) (f:=fun x => P.e x) (g:=fun x => Q.e x)
  · intro i j; rw [P.lift_e]
  intro x; rw [Q.mod_e]

theorem copies_ups (P : Policy b) (n : ℕ) : (P.copies n).ups = n*P.ups := by
  induction n with
  | zero => simp [copies,zero,ups,avg_const]
  | succ n ih =>
    rw [copies,append_ups,ih]
    push_cast
    ring

theorem copies_exc (P : Policy b) (n : ℕ) : (P.copies n).exc = n*P.exc := by
  induction n with
  | zero => simp [copies,zero,exc,avg_const]
  | succ n ih =>
    rw [copies,append_exc,ih]
    push_cast
    ring

theorem exc_nonneg (P : Policy b) : 0 ≤ P.exc := by unfold exc avg; positivity

theorem ups_nonneg (P : Policy b) : 0 ≤ P.ups := by unfold ups avg; positivity

theorem length_pos (P : Policy b) (hb : 0 < b) : 0 < P.length :=
  add_pos_of_nonneg_of_pos P.ups_nonneg (by positivity)

theorem gain_pos (P : Policy b) {C : ℝ} (hC : 0 < C) (hb : 0 < b)
    (h : P.length < C*P.gain) : 0 < P.gain := by
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hC.le hn)) ((P.length_pos hb).trans h)

end Bounds.Budget.Policy
