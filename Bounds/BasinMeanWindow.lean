import Bounds.BasinMeanTails
import Bounds.DensitySharp

/-!
# A simultaneous range of accurate subblocks

For a real scale u and a fixed j sufficiently large, estimates at
all lengths in [u^j, 20 u^j+1] hold to within K/u per halving.
-/
noncomputable section
namespace Bounds.BasinMean
open Real Density Filter Finset
open scoped Classical

def Bad (K u : ℝ) (h x : ℕ) :=
  ∃ b : ℕ, b ≤ h ∧ h ≤ 20*b ∧ K/u*b ≤ |score b x|

def windowSize (j : ℕ) (u : ℝ) := ⌈20*u^j⌉₊

variable {C u K δ : ℝ} {n h j : ℕ}

private theorem mass_periodic {P : ℕ → Prop} (hp : ∀ i, P (i%2^n) ↔ P i)
    {r : ℝ} (hr : 0 ≤ r) (hm : mass (2^n) P ≤ 2^n*r) (M : ℕ) :
    mass M P ≤ (M+(2^n:ℕ))*r := by
  apply mass_complete (by positivity : 0<2^n) hr
  intro a
  rw [mass_eq,Nat.cast_pow,Nat.cast_ofNat]
  rw [mass_eq] at hm
  have ho := sum_odd (b:=n) (fun i => if P i then (1:ℝ) else 0)
    (fun i => by simp [hp]) a 1 (by decide)
  simp only [one_mul] at ho
  exact ho.le.trans hm

private theorem one_window (hc : 1 ≤ C) (hu : 1 ≤ u)
    (hK : 0<K) (hd : 0<δ) (hj : 4 ≤ j) (hj' : 1 ≤ (j:ℝ)*δ)
    (hl : u^j ≤ n) (ht : n ≤ h)
    (h₀ : mass (2^n) (fun x => K*(n:ℝ)^(1-δ) ≤ |score n x|) ≤
      2^n*((1+C)*exp (-(n:ℝ)^(1/4:ℝ)))) (M : ℕ) :
    mass M (fun x => K/u*n ≤ |score n x|) ≤ (M+(2^h:ℕ))*((1+C)*exp (-u)) := by
  have hC := zero_lt_one.trans_le hc
  have hp := zero_lt_one.trans_le hu
  have hn : (0:ℝ)<n := lt_of_lt_of_le (pow_pos hp _) hl
  have hb {r : ℝ} (hr : 0≤r) (hr' : 1 ≤ (j:ℝ)*r) : u ≤ (n:ℝ)^r := by
    apply le_trans _ (rpow_le_rpow (pow_nonneg hp.le j) hl hr)
    rw [←rpow_natCast_mul hp.le]
    exact (rpow_one u).symm.le.trans (rpow_le_rpow_of_exponent_le hu hr')
  have hd' := hb hd.le hj'
  have hf := hb (by norm_num : (0:ℝ) ≤ 1/4) (by
    linarith only [show (4:ℝ)≤j by exact_mod_cast hj])
  have he : K*(n:ℝ)^(1-δ) ≤ K/u*n := by
    rw [rpow_sub hn,rpow_one,←mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) hp hd'
  apply le_trans (mass_mono le_rfl (fun x _ h => he.trans h))
  apply le_trans (mass_periodic (fun x => by unfold score;rw [best_mod]) (by positivity) h₀ M)
  have hh : (2^n:ℕ) ≤ 2^h := Nat.pow_le_pow_right (by decide) ht
  gcongr

theorem window_bounds (hu : 1 ≤ u) (j : ℕ) :
    20*u^j ≤ windowSize j u ∧ (windowSize j u:ℝ) ≤ 21*u^j := by
  have hp := one_le_pow₀ (n:=j) hu
  unfold windowSize
  exact ⟨Nat.le_ceil _,by linarith only [hp,Nat.ceil_lt_add_one (show 0 ≤ 20*u^j by linarith only [hp])]⟩

theorem accurate_of_tail (hc : 1 ≤ C)
    (hδ : 0<δ) (hK : 0<K) (h : ∀ n : ℕ, 1 ≤ n →
    mass (2^n) (fun x => K*(n:ℝ)^(1-δ) ≤ |score n x|) ≤
      2^n*((1+C)*exp (-(n:ℝ)^(1/4:ℝ)))) :
    ∃ j : ℕ, 4 ≤ j ∧ ∃ K : ℝ, 0<K ∧ ∀ᶠ u : ℝ in atTop,
      ∀ M : ℕ, mass M (Bad K u (windowSize j u)) ≤
        (M+(2^(windowSize j u):ℕ))*exp (-(1/2)*u) := by
  obtain ⟨i,hi⟩ := exists_nat_gt (1/δ)
  let j := i+4
  have hj : 4 ≤ j := by unfold j;omega
  have hj' : 1 ≤ (j:ℝ)*δ := by
    unfold j
    push_cast
    linarith only [(div_lt_iff₀ hδ).mp hi,hδ]
  have hC := zero_lt_one.trans_le hc
  refine ⟨j,hj,K,hK,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    poly_exp j (show 0<22*(1+C) by positivity) (show (0:ℝ)<1/2 by norm_num)] with u hu he M
  let H := windowSize j u
  let Q := fun n x => H ≤ 20*n ∧ K/u*n ≤ |score n x|
  have hg (n : ℕ) (hn : n < H+1) :
      mass M (Q n) ≤ (M+(2^H:ℕ))*((1+C)*exp (-u)) := by
    by_cases hl : H ≤ 20*n
    · have hh : (H:ℝ) ≤ 20*n := by exact_mod_cast hl
      have hl' : u^j ≤ n := by linarith only [hh,(window_bounds hu j).1]
      have hn' : 1 ≤ n := Nat.cast_le (α:=ℝ) |>.mp (by
        rw [Nat.cast_one];exact (one_le_pow₀ hu).trans hl')
      have h₀ := h n hn'
      exact (mass_mono (P:=Q n) le_rfl (fun x _ h => h.2)).trans
        (one_window hc hu hK hδ hj hj' hl' (show n≤H by omega) h₀ M)
    rw [mass_zero fun x _ h => hl h.1]
    positivity
  apply le_trans (mass_bind (P:=Bad K u H) Q (fun _ _ h => ⟨h.choose,Nat.lt_succ_of_le h.choose_spec.1,
    h.choose_spec.2⟩) hg)
  have hh : (↑(H+1:ℕ):ℝ)*(1+C) ≤ exp (1/2*u) := by
    push_cast
    apply le_trans _ he
    have hl : (H:ℝ)+1 ≤ 22*u^j := by
      linarith only [(window_bounds hu j).2,one_le_pow₀ (n:=j) hu]
    linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ 1+C by positivity)]
  have ht := mul_le_mul_of_nonneg_right hh (exp_pos (-u)).le
  rw [←exp_add,show 1/2*u + -u = -(1/2)*u by ring] at ht
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left ht
    (by positivity : (0:ℝ) ≤ M+(2^H:ℕ)))

theorem accurate (hc : 1 ≤ C) (hd : Domination C) :
    ∃ j : ℕ, 4 ≤ j ∧ ∃ K : ℝ, 0<K ∧ ∀ᶠ u : ℝ in atTop,
      ∀ M : ℕ, mass M (Bad K u (windowSize j u)) ≤
        (M+(2^(windowSize j u):ℕ))*exp (-(1/2)*u) := by
  obtain ⟨δ,K,hδ,hK,h⟩ := deviation hc hd
  apply accurate_of_tail hc hδ hK
  intro n hn
  have h₀ := h n hn 0 0 (by simp)
  simpa only [score,inc,count,Nat.zero_add,pow_zero,one_mul,best_zero,Nat.sub_zero] using h₀

end Bounds.BasinMean
