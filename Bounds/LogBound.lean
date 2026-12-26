import Bounds.LadderLog
import Bounds.LogPairs

/-! Uniform operation count with a full logarithmic saving in bit length.
The zero factor at very small bit lengths is intentional. -/
namespace Bounds
open RelaxedCollatz

theorem logInput : LogSaving.Input :=
  by
    intro s hs J K L x y a b hl hj hk hx hx' h
    exact ladderLog hs le_rfl hl hj hk hx hx' h

theorem tau_log_saving :
    ∃ C : ℕ, ∀ x, 0 < x →
      Nat.log 2 (Nat.log 2 x)*tau x ≤ C * (Nat.log 2 x)^2 :=
  LogSaving.cost logInput

theorem all_pairs_log_saving :
    ∃ C : ℕ, ∀ L x y, 0 < x → y%3 ≠ 0 → Nat.log 2 x ≤ L → Nat.log 2 y ≤ L →
      ∃ a b, Runs x a b y ∧ Nat.log 2 L*(a+b) ≤ C * L^2 :=
  LogSaving.pairs logInput

/-- Single operations using the original Step relation. Requiring L ≥ 2
keeps the coefficient multiplying t strictly positive. -/
theorem steps_log_saving :
    ∃ C : ℕ, ∀ L x y : ℕ, 2 ≤ L → 0 < x → Nat.Coprime y 3 →
      x < 2^(L+1) → y < 2^(L+1) →
      ∃ t, Steps t x y ∧ (1+Nat.log 2 L)*t ≤ C * L^2 := by
  obtain ⟨C,hC⟩ := all_pairs_log_saving
  refine ⟨2*C,?_⟩
  intro L x y hL hx hy hl hu
  have h : y%3 ≠ 0 := fun p =>
    Nat.prime_three.coprime_iff_not_dvd.mp hy.symm (Nat.dvd_of_mod_eq_zero p)
  obtain ⟨a,b,p,hp⟩ := hC L x y hx h
    (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hx.ne' hl))
    (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega : y ≠ 0) hu))
  have hs := Nat.log_pos (b:=2) (by decide) hL
  refine ⟨_,runs_steps p hx,?_⟩
  rw [Nat.add_mul,one_mul,Nat.mul_assoc]
  have := Nat.le_mul_of_pos_left (a+b) hs
  omega

theorem Signed.log_saving (c : ℤ) :
    ∃ C : ℕ, ∀ L x y : ℕ, Nat.log 2 x ≤ L → Nat.log 2 y ≤ L →
      (Signed.Path c x y ↔ ∃ i j, Signed.Counted c x i j y ∧ Nat.log 2 L * (i+j) ≤ C * L^2) :=
  LogSaving.all logInput c

end Bounds
