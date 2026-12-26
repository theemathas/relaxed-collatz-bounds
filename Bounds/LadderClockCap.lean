import Bounds.LadderClockPeak

/-!
# Bounding the running cost at early times

Running cost at time i is i plus the ordinary benchmark applied to
the current log height.
-/

noncomputable section
namespace Bounds.Peak
open Density Variable Real Clock
open scoped Classical

variable {x a b y e N h d : ℕ} {u : ℝ}

theorem ups_bound (q : Trace x a b y e) (he : e=0) : a ≤ ups (b+1) x := by
  induction q with
  | nil => exact Nat.zero_le _
  | @up x a b y e p ih =>
    have hx : x%2≠0 := by intro h; simp [h] at he
    have hi := ih (by simpa [hx] using he)
    rw [ups,if_pos (by omega)] at hi
    rw [ups,if_neg hx]
    exact Nat.succ_le_succ hi
  | @down x a b y e p ih =>
    rw [ups,if_pos (by omega),Nat.mul_div_cancel_left _ (by decide)]
    exact ih he

theorem run (p : Trace x a b y e) (hy : 0<y) (hx : x ≤ 2*N) (hb : 2^b ≤ N) :
    (a:ℝ)+b+rate*log y ≤ rate*log N+60+(1+rate*log 3)*((a:ℝ)-b/2) := by
  have hn : 0<N := lt_of_lt_of_le (by positivity) hb
  have ht : 2^b*y ≤ 3^a*(3*N) := by
    have hp := (Cap.offset p).trans
      (Nat.mul_le_mul_left _ (by omega : 2*x+2^b ≤ 5*N))
    rw [pow_succ',mul_assoc] at hp
    rw [show 3^a*(5*N) = 5*(3^a*N) by ring] at hp
    rw [show 3^a*(3*N) = 3*(3^a*N) by ring]
    linarith only [hp,Nat.zero_le (3^a*N),Nat.zero_le (2^b)]
  have hl := log_le_log (by positivity) ((Nat.cast_le (α:=ℝ)).mpr ht)
  push_cast at hl
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_mul (by positivity) (by positivity)] at hl
  have h := rate_eq
  unfold β at h
  linarith only [congrArg (·*(b:ℝ)) h,mul_le_mul_of_nonneg_left hl rate_pos.le,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3))
      rate_pos.le,rate_le]

def Early (N d : ℕ) (u : ℝ) (x : ℕ) :=
  ∀ i ≤ 40*d, (i:ℝ)+rate*log (Prefix.ordinary^[i] (2*x+1)) ≤ price N u * log N

theorem early {x : ℕ} (sz : Size N d) (hu : 1 ≤ u) (hx : x<N)
    (hh : ¬ HighAt (50*d) (4*√(u*(50*d:ℕ))) (2*x+1)) : Early N d u x := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast sz.hd
  have hL : 1 ≤ log N := by linarith only [hd,sz.lo]
  have hv : 1 ≤ √(u*log N) := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hu hL)
  intro i hi
  obtain ⟨a,b,p,rfl⟩ := Resample.ordinary_trace (2*x+1) i
  have hd' := sz.hd
  have hp : ¬ 4*√(u*((50*d:ℕ):ℝ)) ≤ 2*(ups (b+1) (2*x+1):ℝ)-(↑(b+1:ℕ):ℝ) :=
    fun h => hh ⟨b+1,by omega,h⟩
  have hb : ((50*d:ℕ):ℝ) ≤ log N := by push_cast; linarith only [sz.lo,hd]
  have ht := sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb (zero_le_one.trans hu))
  have h₁ : (a:ℝ)-b/2 ≤ 3*√(u*log N) := by
    rw [Nat.cast_succ] at hp
    linarith only [lt_of_not_ge hp,ht,hv,(Nat.cast_le (α:=ℝ)).mpr (ups_bound p rfl)]
  have h₂ : 0 ≤ 1+rate*log 3 := by
    have := rate_pos
    have := log_pos (by norm_num : (1:ℝ)<3)
    positivity
  have h₃ : 1+rate*log 3 ≤ 61 := by
    linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (by norm_num : (0:ℝ)<3)) rate_pos.le,rate_le]
  have h₄ : 2^b ≤ N := (Nat.pow_le_pow_right (by decide)
    (show b ≤ 1000*d by omega)).trans sz.bits
  rw [paid (zero_lt_one.trans_le hL)]
  push_cast
  linarith only [run p (p.pos (by omega)) (by omega) h₄,hv,
    mul_le_mul_of_nonneg_left h₁ h₂,
    mul_le_mul_of_nonneg_right h₃ (sqrt_nonneg (u*log N))]

theorem odd_le (P : ℕ → Prop) (N : ℕ) :
    mass N (fun x => P (2*x+1)) ≤ mass (2*N) P := by
  apply le_trans (le_add_of_nonneg_left (mass_nonneg N (fun x => P (2*x))))
  simp only [mass_eq,sum_even_odd,le_refl]

theorem early_mass (sz : Size N d) (hu : 1≤u) :
    mass N (fun x => ¬ Early N d u x) ≤ 3*N*exp (-u) := by
  have hd := sz.hd
  let P := HighAt (50*d) (4*√(u*(50*d:ℕ)))
  refine (mass_mono (Q:=fun x => P (2*x+1)) le_rfl ?_).trans ((odd_le P N).trans
    ((high (zero_lt_one.trans_le hu) (by omega : 0<50*d) _).trans ?_))
  · intro x hx h
    exact Classical.byContradiction fun hh => h (early sz hu hx hh)
  have hb : 2^((50:ℕ)*d) ≤ N := (Nat.pow_le_pow_right (by decide)
    (show 50*d ≤ 1000*d by omega)).trans sz.bits
  have hb' : (2:ℝ)^(50*d) ≤ N := by exact_mod_cast hb
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith only [hb']) (exp_pos _).le

#print axioms early_mass
end Bounds.Peak
