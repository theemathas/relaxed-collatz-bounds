import Bounds.PowerBase

/-! At the final scales the cost of a union over all possible
clock values is small compared with the binary concentration gain. -/
noncomputable section
namespace Bounds.Resample
open Real Filter Finset Density
open scoped Classical

variable {C D δ : ℝ} {h N z : ℕ}

theorem terminal_count (hd : 0 < D) (hd' : 0 ≤ δ)
    (hp : 1+(1+δ)/2 ≤ D*drift ((1+δ)/2))
    (hh : D*log 2 ≤ h) (hh' : 1 ≤ h)
    (hN : 2^(1000*h) ≤ N) (hz : h+1 ≤ z)
    (hc : D*log (2*N:ℕ) ≤ C*log N)
    (ht : D*log (2*N:ℕ) ≤ (2:ℝ)^h) :
    fail C z N ≤ 2/2^h + 8*(D*log (2*N:ℕ)+1)^3*exp (-(δ^2/2)*h) := by
  let T := ⌊D*log (2*N:ℕ)⌋₊
  let P := Hit (High h δ) T (2^h)
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hh₂ : (T:ℝ) ≤ D*log (2*N:ℕ) := Nat.floor_le
    (mul_nonneg hd.le (log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega))))
  have ht' : T ≤ 2^h := by exact_mod_cast hh₂.trans ht
  have sub : mass N (fun x => ¬ hit C N z x) ≤
      mass N (fun x => 2^h*x < N) + mass N (fun x => P (2*x+1)) := by
    apply le_trans _ (mass_or ..)
    apply mass_mono le_rfl
    intro x hx hv
    by_contra! hbad
    have hl : D*log (2*x+1:ℕ) ≤ D*log (2*N:ℕ) :=
      mul_le_mul_of_nonneg_left (log_le_log (by positivity)
        (by exact_mod_cast (show 2*x+1 ≤ 2*N by omega))) hd.le
    obtain ⟨a,b,y,q,he,hy⟩ := ordinary_short (by omega : 0<2*x+1) hd hp hh
      (Nat.floor_mono hl) ht' hbad.2
    apply hv
    refine ⟨a+b,?_,?_,?_⟩
    · rw [Nat.cast_add]; exact ordinary_clock q hy hh' hN hbad.1
    · rw [Nat.cast_add]; exact he.trans (hl.trans hc)
    rw [Prefix.iterate q rfl]
    exact hy.le.trans (Nat.pow_le_pow_right (by decide) hz)
  have hh₃ : 2^h ≤ N := le_trans (Nat.pow_le_pow_right (by decide)
    (show h ≤ 1000*h by omega)) hN
  have hy : mass (2*N) P ≤ 4*↑(2*N:ℕ)*((T:ℝ)+1)^3*exp (-(δ^2/2)*h) :=
    mass_hit (by positivity) ht' (exp_pos _).le (fun M => by simpa using mass_high h M hd')
  have he : mass N (fun x => P (2*x+1)) ≤
      4*(2*(N:ℝ))*(D*log (2*N:ℕ)+1)^3*exp (-(δ^2/2)*h) := by
    apply le_trans ((mapped_count N P).trans hy)
    rw [Nat.cast_mul,Nat.cast_ofNat]
    gcongr
    simpa using hh₂
  unfold fail
  rw [div_le_iff₀ (by positivity)]
  apply le_trans (sub.trans (add_le_add (small_count N h hh₃) he))
  exact le_of_eq (by ring)

end Bounds.Resample
