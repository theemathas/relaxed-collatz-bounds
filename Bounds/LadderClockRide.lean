import Bounds.LadderClockCap

/-!
# A running clock test

Record a common upper bound on the elapsed time plus the benchmark
cost to go. Keep the comparison block before the terminal time so a
suffix test always descends from a successful resampled trajectory.
-/

noncomputable section
namespace Bounds.Ride
open Real Density Finset Clock Resample Variable
open scoped Classical

variable {N M x y b t k d s r z m : ℕ} {u v H : ℝ}

def Runs (N z k x : ℕ) (H : ℝ) : Prop :=
  ∃ t : ℕ, log N/10 ≤ (k:ℝ)+t ∧ Prefix.ordinary^[t] x ≤ 2^z ∧
    ∀ j ≤ t, (k:ℝ)+j+rate*log (Prefix.ordinary^[j] x) ≤ H

def Pass (N z : ℕ) (u : ℝ) (x : ℕ) :=
  Runs N z 0 (2*x+1) (price N u*log N)

def bad (N z : ℕ) (u : ℝ) :=
  mass N (fun x => ¬Pass N z u x)/N

def endAt (N r z : ℕ) (u : ℝ) (b y : ℕ) :=
  Runs N z (b+r) y (price N u*log N)

theorem splice (hs : Peak.Early N d u x) (hb : b+r ≤ 40*d)
    (hp : endAt N r z u b (Prefix.ordinary^[b+r] (2*x+1))) :
    Pass N z u x := by
  obtain ⟨t,hl,ht,h⟩ := hp
  refine ⟨t+(b+r),?_,?_,?_⟩
  · push_cast at hl ⊢
    linarith only [hl]
  · rwa [Function.iterate_add_apply]
  intro j hj
  rw [Nat.cast_zero,zero_add]
  rcases le_total j (b+r) with he|he
  · exact hs j (he.trans hb)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [add_comm (b+r),Function.iterate_add_apply,Nat.cast_add,add_comm (k:ℝ)]
  exact h k (by omega)

structure Balance (N M d s : ℕ) (u v : ℝ) : Prop where
  low : log N/10 ≤ (d:ℝ)+s+log M/10
  high : (d:ℝ)+s+price M v*log M ≤ price N u*log N

theorem balance (h : Clock.Step N M d s (6*√(u/d))) (hu : 10^7 ≤ u)
    (hv : √(v*log M) ≤ (1-1/1000000)*√(u*log N)) :
    Balance N M d s u v := by
  have hn := h.pos.trans (log_lt_log (Nat.cast_pos.mpr h.hm) (Nat.cast_lt.mpr h.lt))
  have hd : (1:ℝ) ≤ d := by exact_mod_cast h.hd
  have h₁ := (target d hd (show 1 ≤ u by linarith only [hu])).2
  have h₂ := sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (show (d:ℝ) ≤ log N by linarith only [hd,h.lo]) (show 0 ≤ u by linarith only [hu]))
  refine ⟨h.left,?_⟩
  rw [paid h.pos,paid hn]
  linarith only [h.right,hv,h₁,h₂,sqrt_nonneg (u*log N)]

theorem drop (h : Balance N M d s u v) (hb : (t:ℝ)+m ≤ log M/10)
    (hp : Pass M z v x) :
    endAt N (d+m) z u (s+t) (Prefix.ordinary^[t+m] (2*x+1)) := by
  obtain ⟨l,hl,ht,hc⟩ := hp
  rw [Nat.cast_zero,zero_add] at hl
  have hi : t+m ≤ l := by exact_mod_cast hb.trans hl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  refine ⟨k,?_,?_,?_⟩
  · push_cast at hl ⊢
    linarith only [hl,h.low]
  · rw [add_comm (t+m),Function.iterate_add_apply] at ht
    exact ht
  intro j hj
  have hh := hc (j+(t+m)) (by omega)
  rw [Function.iterate_add_apply] at hh
  push_cast at hh ⊢
  linarith only [h.high,hh]

end Bounds.Ride
