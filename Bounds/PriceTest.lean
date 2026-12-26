import Bounds.SpeedTest
import Bounds.PriceMeanCost

/-! Read a window after restarting at a bounded shift. -/
noncomputable section
namespace Bounds.Price
open Density Finset
open Speed (read read_mod pull)
open scoped Classical

def Window (t p : ℝ) (n w x : ℕ) : Prop :=
  ∃ j : ℕ, n ≤ j ∧ j ≤ w ∧ A t j x ≤ p*j

def Probe (t p : ℝ) (n w a b x : ℕ) : Prop :=
  ∃ l < 1001, ∃ h < 1001, Window t p n w (read a b x + l + h*(2^w-1))

variable {a b x y l h n w m i : ℕ} {t p ε : ℝ}

theorem window_mod (ht : 0 ≤ t) (h : x ≡ y [MOD 2^w]) :
    Window t p n w x ↔ Window t p n w y := by
  unfold Window
  refine exists_congr fun j => ?_
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hj
  rw [A_modEq t ht (h.of_dvd (pow_dvd_pow _ hj))]

theorem probe_of_join (ht : 0 ≤ t) (hl : l ≤ 1000) (hh : h ≤ 1000)
    (he : y+h = read a b x+l) (hw : Window t p n w y) :
    Probe t p n w a b x := by
  refine ⟨l,by omega,h,by omega,?_⟩
  rw [← he,add_assoc,show h+h*(2^w-1)=2^w*h by
    rw [← mul_one_add,Nat.add_sub_of_le (Nat.one_le_pow _ _ (by decide)),mul_comm]]
  exact (window_mod ht (show y+2^w*h ≡ y [MOD 2^w] from Nat.add_mul_mod_self_left ..)).mpr hw

theorem probe_mod (ht : 0 ≤ t) (h : b+w ≤ m) :
    Probe t p n w a b (x%2^m) ↔ Probe t p n w a b x := by
  unfold Probe
  apply exists_congr
  intro l
  apply and_congr_right
  intro _
  apply exists_congr
  intro i
  exact and_congr_right fun _ => window_mod ht (((read_mod a x h).add_right _).add_right _)

theorem probe_mass (ht : 0 ≤ t)
    (hwin : mass (2^w) (Window t p n w) ≤ (2:ℝ)^w * ε)
    (x a : ℕ) (hb : i ≤ b) (hw : b+w ≤ i+m) :
    mass (2^m) (fun y => Probe t p n w a b (x+2^i*y)) ≤
      1001 * (1001 * ((2:ℝ)^m * ε)) := by
  let T := fun l h y => Window t p n w (read a b (x+2^i*y)+l+h*(2^w-1))
  have hp : ∀ z, Window t p n w (z%2^w) ↔ Window t p n w z :=
    fun z => window_mod ht (Nat.mod_mod _ _)
  have hs (l h : ℕ) : mass (2^m) (T l h) ≤ (2:ℝ)^m*ε := by
    simpa [T,add_assoc] using pull hp hwin x a (l+h*(2^w-1)) hb hw
  have hl (l : ℕ) : mass (2^m) (fun y => ∃ h < 1001, T l h y) ≤
      1001 * ((2:ℝ)^m * ε) := by
    simpa using mass_bind (N:=2^m) (H:=1001) (P:=fun y => ∃ h < 1001, T l h y)
      (T l) (fun _ _ h => h) (fun h _ => hs l h)
  simpa using mass_bind (N:=2^m) (H:=1001) (P:=fun y => Probe t p n w a b (x+2^i*y))
    (fun l y => ∃ h < 1001, T l h y) (fun _ _ h => h) (fun l _ => hl l)

end Bounds.Price
