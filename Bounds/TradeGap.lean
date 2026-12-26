import Bounds.TradeReciprocal

/-! Logarithmic deviation from multiplication by powers of two and three.
The deviation is nonnegative on every trace, and uniformly bounded on
every efficient trace between arbitrary positive endpoints. -/

noncomputable section
namespace Bounds.Trade
open Density Real Finset

variable {x a b y e i j h K : ℕ} {d : Record}

def loss (x a b y : ℕ) : ℝ := log y - log x - a*log 3 + b*log 2

theorem loss_nonneg (p : Trace x a b y e) (hx : 0 < x) :
    0 ≤ loss x a b y := by
  have hp : 0 < slope a b * x := mul_pos (slope_pos ..) (by positivity)
  have h := log_le_log hp p.lower
  rw [log_mul (slope_pos ..).ne' (by positivity),slope_log] at h
  unfold loss
  linarith

theorem log_up (hx : 0 < x) :
    log ((3*x+1:ℕ):ℝ) - log x - log 3 ≤ (x:ℝ)⁻¹ := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < (3*x+1)/(3*x) by positivity)
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at h
  have hz : (3*(x:ℝ)+1)/(3*x) = 1+(x:ℝ)⁻¹/3 := by field_simp
  rw [hz] at h
  push_cast
  linarith [show 0 ≤ (x:ℝ)⁻¹ by positivity]

theorem nil_eq (p : Trace x a b y e) (h : a+b=0) : x=y := by
  cases p with
  | nil => rfl
  | up => omega
  | down => omega

theorem loss_unit (p : Trace x a b y e) (hx : 0 < x) (h : a+b=1) :
    loss x a b y ≤ (x:ℝ)⁻¹ := by
  cases p with
  | nil => omega
  | @up x a b y e p =>
    rw [← nil_eq p (by omega),show a=0 by omega,show b=0 by omega]
    simpa [loss] using log_up hx
  | @down x a b y e p =>
    have hx' : 0 < x := by omega
    rw [← nil_eq p (by omega),show a=0 by omega,show b=0 by omega]
    unfold loss
    push_cast
    rw [log_mul (by positivity) (by positivity)]
    linarith [show (0:ℝ) ≤ (2*(x:ℝ))⁻¹ by positivity]

def potential (d : Record) (i : ℕ) :=
  log (d.val i) - d.up i*log 3 + d.down i*log 2

theorem Route.change (r : Route d x a b y e) (hx : 0 < x)
    (hi : i < a+b) : potential d (i+1) ≤ potential d i + weight d i := by
  obtain ⟨u,v,f,p,hp,hu,hv,hf⟩ := r.slice i (i+1) (by omega) (by omega)
  have := loss_unit p (r.pos hx hi.le) (by omega)
  unfold potential weight
  rw [← hu,← hv]
  push_cast
  unfold loss at this
  linarith

theorem Route.telescope (r : Route d x a b y e) (hx : 0 < x) :
    loss x a b y ≤ ∑ i ∈ range (a+b), weight d i := by
  have h : ∀ n ≤ a+b, potential d n ≤ potential d 0 + ∑ i ∈ range n, weight d i := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,← add_assoc]
      exact (r.change hx hn).trans (add_le_add (ih (by omega)) le_rfl)
  have hh := h (a+b) le_rfl
  obtain ⟨h₀,h₁,h₂,_⟩ := r.init
  obtain ⟨h₃,h₄,h₅,_⟩ := r.final
  simp only [potential,h₀,h₁,h₂,h₃,h₄,h₅,Nat.cast_zero,zero_mul,sub_zero,add_zero] at hh
  unfold loss
  linarith

theorem Route.loss_le (r : Route d x a b y e) (hx : 0 < x) (opt : Efficient x a b y e)
    (hk : LocalBudget K) (hlo : ∀ i < a+b, 2^h ≤ d.val i) :
    loss x a b y ≤ total K * decay^h :=
  (r.telescope hx).trans (r.reciprocal hx opt hk (Finset.Subset.refl _)
    (fun i hi => hlo i (mem_range.mp hi)))

theorem loss_le (p : Trace x a b y e) (hx : 0 < x) (opt : Efficient x a b y e)
    (hk : LocalBudget K) : loss x a b y ≤ total K := by
  obtain ⟨d,r⟩ := record p
  simpa using r.loss_le (h:=0) hx opt hk
    (fun i hi => Nat.succ_le_of_lt (r.pos hx hi.le))

end Bounds.Trade
