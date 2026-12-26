import Bounds.SpeedRecord
import Bounds.SpeedCountDef
import Bounds.DensityExponential

/-! Tests on dyadic intervals after a prescribed multiplier and shift.
The floor is important. The unread bits act with an odd multiplier. -/

noncomputable section
namespace Bounds.Speed
open Density Finset
open scoped Classical

def read (a b x : ℕ) := 3^a*x/2^b

def Window (p : ℝ) (n w x : ℕ) : Prop :=
  ∃ j : ℕ, n ≤ j ∧ j ≤ w ∧ (best j x:ℝ) ≤ p*j

def Probe (p : ℝ) (n w a b x : ℕ) : Prop :=
  ∃ l < 1001, ∃ h < 1001, Window p n w (read a b x + l + h*(2^w-1))

def Blank (n a b x : ℕ) : Prop :=
  ∃ l < 5, 2^n ∣ read a b x + l

variable {a b x y l h n w w' m i j : ℕ} {p ε : ℝ}

theorem read_more (a b x y : ℕ) : read a b (x+2^b*y) = read a b x + 3^a*y := by
  rw [read,read,mul_add,mul_left_comm (3^a),Nat.add_mul_div_left _ _ (by positivity)]

theorem read_mod (a x : ℕ) (h : b+w ≤ m) : read a b (x%2^m) ≡ read a b x [MOD 2^w] := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  nth_rw 2 [← Nat.mod_add_div x (2^(b+w+k))]
  rw [Nat.add_assoc b, pow_add 2 b (w+k), mul_assoc, read_more, pow_add 2 w k]
  rw [mul_assoc (2^w),mul_left_comm (3^a)]
  exact (Nat.add_mul_mod_self_left ..).symm

theorem window_mod (h : x ≡ y [MOD 2^w]) :
    Window p n w x ↔ Window p n w y := by
  unfold Window
  refine exists_congr fun j => ?_
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hj
  rw [best_modEq (h.of_dvd (pow_dvd_pow _ hj))]

theorem probe_of_join (hl : l ≤ 1000) (hh : h ≤ 1000)
    (he : y+h = read a b x+l) (hw : Window p n w y) :
    Probe p n w a b x := by
  refine ⟨l,by omega,h,by omega,?_⟩
  rw [← he,add_assoc,show h+h*(2^w-1)=2^w*h by
    rw [← mul_one_add,Nat.add_sub_of_le (Nat.one_le_pow _ _ (by decide)),mul_comm]]
  exact (window_mod (show y+2^w*h ≡ y [MOD 2^w] from Nat.add_mul_mod_self_left ..)).mpr hw

theorem probe_mod (h : b+w ≤ m) :
    Probe p n w a b (x%2^m) ↔ Probe p n w a b x := by
  unfold Probe
  apply exists_congr
  intro l
  apply and_congr_right
  intro _
  apply exists_congr
  intro i
  exact and_congr_right fun _ => window_mod (((read_mod a x h).add_right _).add_right _)

theorem blank_mod (h : b+n ≤ m) :
    Blank n a b (x%2^m) ↔ Blank n a b x := by
  unfold Blank
  apply exists_congr
  intro l
  exact and_congr_right fun _ => ((read_mod a x h).add_right _).dvd_iff dvd_rfl

def ind (P : ℕ → Prop) (x : ℕ) : ℝ := if P x then 1 else 0

theorem mass_two (P : ℕ → Prop) (n : ℕ) :
    mass (2^n) P = (2:ℝ)^n * avg n (ind P) := by
  rw [mass_eq,avg, mul_div_cancel₀ _ (by positivity)]
  rfl

theorem pull_aux {P : ℕ → Prop}
    (hper : ∀ x, P (x%2^w) ↔ P x) (hmass : mass (2^w) P ≤ (2:ℝ)^w * ε)
    (x a k : ℕ) (hw : w ≤ m) :
    avg m (fun j => ind P (x + 3^a*j + k)) ≤ ε := by
  have h : ∀ y, ind P (y%2^w) = ind P y := by intro y; simp [ind,hper]
  have h3 : 3^a%2 ≠ 0 := by rw [Nat.pow_mod 3, show 3%2=1 by decide,one_pow]; decide
  have hq : avg w (ind P) ≤ ε := by
    rw [mass_two] at hmass
    exact le_of_mul_le_mul_left hmass (by positivity)
  have hle : avg m (ind P) ≤ ε := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hw
    rwa [avg_large z _ h]
  have h' : ∀ y, ind P (y%2^m) = ind P y := by
    intro y
    rw [← h (y%2^m),Nat.mod_mod_of_dvd y (pow_dvd_pow _ hw), h y]
  simpa only [add_right_comm _ k,avg_odd (ind P) h' (x+k) _ h3] using
    (show avg m (fun j => ind P (x+k+3^a*j)) ≤ ε by
      rwa [avg_odd (ind P) h' (x+k) _ h3])

theorem pull {P : ℕ → Prop} (hper : ∀ x, P (x%2^w) ↔ P x)
    (hmass : mass (2^w) P ≤ (2:ℝ)^w * ε) (x a k : ℕ)
    (hb : i ≤ b) (hw : b+w ≤ i+m) :
    mass (2^m) (fun y => P (read a b (x+2^i*y)+k)) ≤ (2:ℝ)^m * ε := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ m by omega)
  rw [mass_two, avg_split]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (avg_const s ε).le
  apply avg_mono
  intro y
  have h (j : ℕ) : x+2^i*(y+2^s*j) = x+2^i*y+2^(i+s)*j := by
    rw [pow_add,mul_add,add_assoc,mul_assoc]
  change avg t (fun j => ind P (read a (i+s) (x+2^i*(y+2^s*j))+k)) ≤ ε
  simp only [h, read_more]
  exact pull_aux hper hmass _ _ _ (by omega)


theorem blank_mass (x a : ℕ) (hb : i ≤ b) (hw : b+n ≤ i+m) :
    mass (2^m) (fun y => Blank n a b (x+2^i*y)) ≤ 5*((2:ℝ)^m * (1/2^n)) := by
  let P := fun z => 2^n ∣ z
  have hp : ∀ z, P (z%2^n) ↔ P z :=
    fun z => (show z%2^n ≡ z [MOD 2^n] from Nat.mod_mod _ _).dvd_iff dvd_rfl
  have he : mass (2^n) P ≤ (2:ℝ)^n * (1/2^n) := by
    rw [mul_one_div_cancel (by positivity)]
    apply (mass_mono (P:=P) (Q:=fun z => z < 1) le_rfl ?_).trans
    · simpa using mass_small (2^n) 1
    intro z hz hd
    by_contra! h
    exact hz.not_ge (Nat.le_of_dvd h hd)
  simpa using (mass_bind (N:=2^m) (H:=5)
    (P:=fun y => Blank n a b (x+2^i*y))
    (fun l y => P (read a b (x+2^i*y)+l))
    (fun _ _ h => h) (fun l _ => pull hp he x a l hb hw))


theorem probe_mass
    (hwin : mass (2^w) (Window p n w) ≤ (2:ℝ)^w * ε)
    (x a : ℕ) (hb : i ≤ b) (hw : b+w ≤ i+m) :
    mass (2^m) (fun y => Probe p n w a b (x+2^i*y)) ≤
      1001 * (1001 * ((2:ℝ)^m * ε)) := by
  let T := fun l h y => Window p n w (read a b (x+2^i*y)+l+h*(2^w-1))
  have hp : ∀ z, Window p n w (z%2^w) ↔ Window p n w z :=
    fun z => window_mod (Nat.mod_mod _ _)
  have hs (l h : ℕ) : mass (2^m) (T l h) ≤ (2:ℝ)^m*ε := by
    simpa [T,add_assoc] using pull hp hwin x a (l+h*(2^w-1)) hb hw
  have hl (l : ℕ) : mass (2^m) (fun y => ∃ h < 1001, T l h y) ≤
      1001 * ((2:ℝ)^m * ε) := by
    simpa using mass_bind (N:=2^m) (H:=1001) (P:=fun y => ∃ h < 1001, T l h y)
      (T l) (fun _ _ h => h) (fun h _ => hs l h)
  simpa using mass_bind (N:=2^m) (H:=1001) (P:=fun y => Probe p n w a b (x+2^i*y))
    (fun l y => ∃ h < 1001, T l h y) (fun _ _ h => h) (fun l _ => hl l)

end Bounds.Speed
