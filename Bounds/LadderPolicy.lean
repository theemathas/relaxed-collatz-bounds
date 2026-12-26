import Bounds.PowerLaw
import Bounds.LadderClockScale
import Bounds.OrbitFinish

/-!
# An ordinary policy with quadratic terminal penalty

Keep the earliest optimum of a finite comparison between elapsed time
and the bit length squared of the current value. The comparison uses
no knowledge of whether the ordinary orbit reaches 1.
-/

noncomputable section
namespace Bounds.Plan
open Real Density Finset Clock Resample Variable Filter
open scoped Classical

variable {R x k n y d N : ℕ}

def fee (R t x : ℕ) := t+R*(Nat.log 2 (Prefix.ordinary^[t] x))^2

theorem exists_value (R x : ℕ) : ∃ n, ∃ t, fee R t x = n := ⟨_,0,rfl⟩

def score (R x : ℕ) := Nat.find (exists_value R x)
def clock (R x : ℕ) := Nat.find (Nat.find_spec (exists_value R x))
def halt (R x : ℕ) := Prefix.ordinary^[clock R x] x

theorem at_clock (R x : ℕ) : fee R (clock R x) x = score R x :=
  Nat.find_spec (Nat.find_spec (exists_value R x))

theorem value (R x : ℕ) :
    clock R x+R*(Nat.log 2 (halt R x))^2 = score R x := at_clock R x

theorem score_le (R t x : ℕ) : score R x ≤ fee R t x :=
  Nat.find_min' (exists_value R x) ⟨t,rfl⟩

theorem now (R x : ℕ) : score R x ≤ R*(Nat.log 2 x)^2 := by
  simpa [fee] using score_le R 0 x

theorem cost (R x k : ℕ) : score R x ≤ k+score R (Prefix.ordinary^[k] x) := by
  rw [←at_clock R (Prefix.ordinary^[k] x)]
  apply (score_le R (clock R (Prefix.ordinary^[k] x)+k) x).trans
  unfold fee
  rw [Function.iterate_add_apply]
  omega

theorem optimal (h : k ≤ clock R x) :
    score R x = k+score R (Prefix.ordinary^[k] x) := by
  apply le_antisymm (cost R x k)
  apply (Nat.add_le_add_left (score_le R (clock R x-k) (Prefix.ordinary^[k] x)) k).trans
  rw [←at_clock R x]
  unfold fee
  rw [←Function.iterate_add_apply,Nat.sub_add_cancel h]
  omega

theorem late (hr : 1 ≤ R) (_hd : 1 ≤ d)
    (hx : 2^(150*d) ≤ x) (hy : score R x ≤ R*(100*d)^2) :
    40*d ≤ clock R x := by
  by_contra! ht
  obtain ⟨a,b,p,he⟩ := Resample.ordinary_trace x (clock R x)
  have hb : 2^(110*d) ≤ halt R x := by
    have hh : (2:ℝ)^(110*d+b) ≤ (x:ℝ) :=
      by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : 110*d+b ≤ 150*d)).trans hx
    apply Nat.cast_le (α:=ℝ) |>.mp
    change (↑(2^(110*d):ℕ):ℝ) ≤ ↑(Prefix.ordinary^[clock R x] x)
    apply le_trans _ p.lower
    unfold Density.slope
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),Nat.cast_pow,Nat.cast_ofNat,←pow_add]
    exact hh.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num)))
  have hm := Nat.le_log_of_pow_le (by decide : 1 < 2) hb
  have h₁ : R*(100*d)^2 < R*(Nat.log 2 (halt R x))^2 := by
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (by omega : 100*d < Nat.log 2 (halt R x)) (by decide)) hr
  have h₂ := value R x
  omega

structure Band (d N : ℕ) : Prop where
  pos : 0<N
  lo : 250*d ≤ log N
  hi : log N ≤ 2000*d

theorem Band.self (h : Size N d) : Band d N :=
  ⟨h.hn,by linarith only [h.lo,Nat.cast_nonneg (α:=ℝ) d],h.hi⟩

theorem Band.next {M s : ℕ} {ε : ℝ} (h : Clock.Step N M d s ε) : Band d M :=
  ⟨h.hm,by linarith only [h.low,h.lo],
    (log_le_log (Nat.cast_pos.mpr h.hm) (Nat.cast_le.mpr h.lt.le)).trans h.hi⟩

theorem Band.large (p : Band d N) : 2^(150*d)*2^d ≤ N := by
  have hn := p.pos
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow]
  push_cast
  linarith only [p.lo,mul_le_mul_of_nonneg_left log2_bounds.2 (Nat.cast_nonneg d),
    Nat.cast_nonneg (α:=ℝ) d]

theorem Band.score (p : Band d N) (hd : 1 ≤ d) (hx : x<N) (R : ℕ) :
    score R (2*x+1) ≤ R*(5000*d)^2 := by
  have hn := p.pos
  have h₁ : (2:ℝ)^(Nat.log 2 (2*x+1)) ≤ 2*N := by
    exact_mod_cast (Nat.pow_log_le_self 2 (show 2*x+1 ≠ 0 by omega)).trans
      (show 2*x+1 ≤ 2*N by omega)
  have h₂ := log_le_log (by positivity) h₁
  rw [log_pow,log_mul (by positivity) (by positivity)] at h₂
  have hh : (Nat.log 2 (2*x+1):ℝ) ≤ 5000*d := by
    linarith only [h₂,p.hi,log2_bounds.2,
      mul_le_mul_of_nonneg_left log2_bounds.1 (Nat.cast_nonneg (Nat.log 2 (2*x+1))),
      show (1:ℝ)≤d by exact_mod_cast hd]
  apply (now _ _).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by exact_mod_cast hh) _)

end Bounds.Plan
