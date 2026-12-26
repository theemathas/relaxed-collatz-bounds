import Bounds.DensityUpper

/-! Soundness of a finite lookahead certificate for the limiting
up count. The proof only uses first moments. -/

noncomputable section
namespace Bounds.Density
open RelaxedCollatz Real Finset Filter
open scoped Classical

theorem avg_add (b : ℕ) (f g : ℕ → ℝ) :
    avg b (fun i => f i + g i) = avg b f + avg b g := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

theorem avg_even_odd (b : ℕ) (f : ℕ → ℝ) :
    avg (b+1) f = (avg b (fun i => f (2*i)) + avg b (fun i => f (2*i+1)))/2 := by
  rw [avg,avg,avg,pow_succ',pow_succ',sum_even_odd]
  ring

/-- The first k+1 bits are prescribed, the next h are free. -/
def localAvg (k h x : ℕ) : ℝ :=
  avg h (fun j => best h (x + 2^(k+1)*j))

theorem localAvg_up (k h x : ℕ) :
    localAvg k h x ≤ 1+localAvg k h (3*x+1) := by
  let f := fun j : ℕ => (best h (3*x+1+2^(k+1)*j):ℝ)
  have hf (j : ℕ) : f (j%2^h) = f j := by
    have hj : j%2^h ≡ j [MOD 2^h] := Nat.mod_mod _ _
    unfold f
    exact congrArg (Nat.cast (R:=ℝ)) (best_modEq ((hj.mul_left _).add_left _))
  change _ ≤ 1+avg h f
  rw [← avg_odd f hf 0 3 (by decide)]
  have e := avg_add h (fun _ => 1) (fun i => f (0+3*i))
  rw [avg_const] at e
  rw [← e]
  apply avg_mono
  intro i
  obtain ⟨y,q⟩ := best_run h (3*(x+2^(k+1)*i)+1)
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (best_le (.up q))
  rw [Nat.cast_add,Nat.cast_one,add_comm _ (1:ℝ)] at hh
  unfold f
  rw [show 3*x+1+2^(k+1)*(0+3*i)=3*(x+2^(k+1)*i)+1 by ring]
  exact hh

theorem localAvg_down (k h y : ℕ) :
    localAvg k (h+1) (2*y) ≤ (localAvg k h y + localAvg k h (y+2^k))/2 := by
  rw [localAvg,avg_even_odd]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply add_le_add
  · apply avg_mono
    intro i
    rw [show 2*y+2^(k+1)*(2*i)=2*(y+2^(k+1)*i) by ring]
    obtain ⟨z,q⟩ := best_run h (y+2^(k+1)*i)
    exact Nat.cast_le.mpr (best_le (.down q))
  apply avg_mono
  intro i
  rw [show 2*y+2^(k+1)*(2*i+1)=2*(y+2^k+2^(k+1)*i) by ring]
  obtain ⟨z,q⟩ := best_run h (y+2^k+2^(k+1)*i)
  exact Nat.cast_le.mpr (best_le (.down q))

theorem avg_localAvg (k h : ℕ) :
    avg (k+1) (localAvg k h) = mean h := by
  unfold localAvg
  rw [← avg_split (k+1) h (fun x => (best h x:ℝ)), Nat.add_comm]
  exact avg_large _ _ (fun x => by rw [best_mod])

/-- Integral potential in units of 1/S, with drift P/S. -/
def Potential (k S P : ℕ) (V : ℕ → ℕ) : Prop :=
  ∀ x, S + V (3*x+1) ≤ V x ∨
    ∃ y, x=2*y ∧ V y + V (y+2^k) ≤ 2*V x + 2*P

theorem Potential.bound {k S P : ℕ} {V : ℕ → ℕ} (v : Potential k S P V)
    (hs : 0 < S) (h x : ℕ) :
    S * localAvg k h x ≤ V x + (P:ℝ)*h := by
  have hs' : 0 ≤ (S:ℝ) := by positivity
  induction h generalizing x with
  | zero => simp [localAvg,avg]
  | succ h ih =>
    generalize hn : V x = n
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih' =>
      rcases v x with up|⟨y,rfl,down⟩
      · have ht := ih' _ (show V (3*x+1)<n by omega) (3*x+1) rfl
        have hle : (S:ℝ)+V (3*x+1) ≤ n := by exact_mod_cast show S+V (3*x+1)≤n by omega
        linarith only [ht,hle,mul_le_mul_of_nonneg_left (localAvg_up k (h+1) x) hs']
      rw [hn] at down
      have hd : (V y:ℝ)+V (y+2^k) ≤ 2*n+2*(P:ℝ) := by exact_mod_cast down
      push_cast
      linarith only [ih y,ih (y+2^k),hd,
        mul_le_mul_of_nonneg_left (localAvg_down k h y) hs']

theorem Potential.mean {k S P : ℕ} {V : ℕ → ℕ} (v : Potential k S P V)
    (hs : 0 < S) (h : ℕ) :
    S * mean h ≤ avg (k+1) (fun x => V x) + (P:ℝ)*h := by
  have e := avg_mono (k+1) (v.bound hs h)
  rw [avg_mul,avg_localAvg,avg_add,avg_const] at e
  exact e

theorem Potential.sound {k S P : ℕ} {V : ℕ → ℕ} (v : Potential k S P V)
    (hs : 0 < S) : S * μ ≤ (P:ℝ) := by
  by_contra! h
  have hd := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (avg (k+1) (fun x => V x) / (S*μ-P))
  have hb := (div_lt_iff₀ hd).mp hn
  linarith only [hb,v.mean hs n,mul_le_mul_of_nonneg_left (μ_mean n)
    (Nat.cast_nonneg (α:=ℝ) S)]

end Bounds.Density
