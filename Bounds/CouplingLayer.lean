import Bounds.CouplingPair
import Bounds.PriceExponential

/-! Sum one-sided differences along an infinite family of odd
multipliers, paying for an initial exponent with qᵃ. -/
noncomputable section
namespace Bounds.Coupling
open Density Real Finset

def tile (w q : ℝ) (b a j x : ℕ) :=
  q^(a+ups b (⌈(3:ℝ)^a*w⌉₊+j+3^a*x))

def edge (w q : ℝ) (b a d j x : ℕ) :=
  max (tile w q b (a+d) j x) (tile w q b a 0 x) - tile w q b a 0 x

def layer (w q : ℝ) (b a x : ℕ) :=
  edge w q b a 1 0 x + ∑ j ∈ range 201, edge w q b a 0 j x

variable {w q K : ℝ} {a j b d x : ℕ}

theorem edge_nonneg (w q : ℝ) (b a d j x : ℕ) : 0 ≤ edge w q b a d j x :=
  sub_nonneg.mpr (le_max_right ..)

theorem layer_nonneg (w q : ℝ) (b a x : ℕ) : 0 ≤ layer w q b a x :=
  add_nonneg (edge_nonneg ..) (sum_nonneg fun _ _ => edge_nonneg ..)

theorem tile_mono (w q : ℝ) (b a x : ℕ) :
    tile w q b a 0 x ≤ tile w q b 0 0 x + ∑ i ∈ range a, layer w q b i x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ]
    have h := le_max_left (tile w q b (a+1) 0 x) (tile w q b a 0 x)
    have h₁ := sum_nonneg (s:=range 201) (fun j _ => edge_nonneg w q b a 0 j x)
    unfold layer edge at *
    linarith

theorem tile_bound (hq : 0 ≤ q) (hu : q ≤ 1) (hj : j < 201) :
    tile w q b a j x ≤ tile w q b 0 0 x + ∑ i ∈ range (b+1), layer w q b i x := by
  by_cases ha : a ≤ b
  · have h := tile_mono w q b a x
    have h₁ := le_max_left (tile w q b (a+0) j x) (tile w q b a 0 x)
    have h₂ := single_le_sum (f:=fun j => edge w q b a 0 j x)
      (fun j _ => edge_nonneg w q b a 0 j x) (mem_range.mpr hj)
    have h₃ := edge_nonneg w q b a 1 0 x
    have h₄ : ∑ i ∈ range (a+1), layer w q b i x ≤ ∑ i ∈ range (b+1), layer w q b i x :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ ha))
        (fun _ _ _ => layer_nonneg ..)
    rw [sum_range_succ] at h₄
    simp only [layer,edge,add_zero] at *
    linarith only [h,h₁,h₂,h₃,h₄]
  apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => layer_nonneg ..)
  unfold tile
  apply pow_le_pow_of_le_one hq hu
  have := ups_le b (⌈(3:ℝ)^0*w⌉₊+0+3^0*x)
  omega

theorem tile_start (w : ℝ) (hq : 0 ≤ q) (b a : ℕ) :
    avg b (tile w q b a 0) = q^a * (half q)^b := by
  have h : (3^a:ℕ)%2 ≠ 0 := by simpa using odd (by decide : 1%2 ≠ 0) a
  rw [←ordinary hq b (⌈(3:ℝ)^a*w⌉₊+0) h,←avg_mul]
  congr 1
  funext x
  rw [tile,pow_add q]

def Local (q K : ℝ) :=
  ∀ b d x y s : ℕ, d ≤ 1 → s%2 ≠ 0 → |gap d x y| ≤ 201 →
    pair q b d x y s ≤ half q^b*(1+(1-q)*K)

theorem near_ceil (hw : 0 ≤ w) (a d : ℕ) (hj : j < 201) :
    |gap d (⌈(3:ℝ)^(a+d)*w⌉₊+j) ⌈(3:ℝ)^a*w⌉₊| ≤ 201 := by
  have h (k : ℕ) := Nat.le_ceil ((3:ℝ)^k*w)
  have h' (k : ℕ) := Nat.ceil_lt_add_one (by positivity : 0 ≤ (3:ℝ)^k*w)
  have hi : (j:ℝ) ≤ 200 := by exact_mod_cast show j ≤ 200 by omega
  have hl : (1:ℝ) ≤ 3^d := one_le_pow₀ (by norm_num)
  have h₀ : (3:ℝ)^(a+d)*w=3^a*w*3^d := by rw [pow_add,mul_right_comm]
  unfold gap
  rw [Nat.cast_add,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
    linarith only [h₀,h (a+d),Nat.cast_nonneg (α:=ℝ) j,
      mul_lt_mul_of_pos_right (h' a) (show (0:ℝ)<3^d by positivity),hl]
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  linarith only [h₀,h' (a+d),hi,mul_le_mul_of_nonneg_right (h a)
    (show (0:ℝ) ≤ 3^d by positivity),hl]

theorem edge_bound (hw : 0 ≤ w) (hq : 0 ≤ q) (hp : Local q K)
    (a b : ℕ) (hd : d ≤ 1) (hj : j < 201) :
    avg b (edge w q b a d j) ≤ (q^a*(1-q))*(half q^b*K) := by
  let X := ⌈(3:ℝ)^(a+d)*w⌉₊+j
  let Y := ⌈(3:ℝ)^a*w⌉₊
  let f := fun x => max (q^(d+ups b (X+3^d*3^a*x))) (q^(ups b (Y+3^a*x)))
  have hf : avg b f ≤ half q^b*(1+(1-q)*K) := hp b d X Y (3^a) hd
    (by simpa using odd (by decide : 1%2 ≠ 0) a) (near_ceil hw a d hj)
  have h (x : ℕ) : edge w q b a d j x = q^a*f x - tile w q b a 0 x := by
    unfold edge f tile X Y
    rw [mul_max_of_nonneg _ _ (pow_nonneg hq _),←pow_add q,←pow_add q,
      ← add_assoc a,pow_add (3:ℕ) a d,mul_comm (3^a:ℕ) (3^d),add_zero]
  have h' : avg b (edge w q b a d j) = q^a*avg b f-avg b (tile w q b a 0) := by
    rw [← avg_mul]
    simp only [avg,h,sum_sub_distrib,sub_div]
  rw [h',tile_start w hq]
  linarith only [mul_le_mul_of_nonneg_left hf (pow_nonneg hq a)]

end Bounds.Coupling
