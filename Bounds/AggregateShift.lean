import Bounds.AggregateDef
import Bounds.AggregateRecords

/-! Expose exactly j low bits. Minimize the number of previous ups
over all prefixes with at most f exceptions, and charge the excess
over this minimum as the initial exponent of the suffix. Its fresh
integer input is transformed by a single odd multiplier. -/

noncomputable section
namespace Bounds.Aggregate
open Density Real
open scoped Classical

variable {w t : ℝ} {x a y b e i j z f u v g m : ℕ}

def Eligible (w : ℝ) (i j f n : ℕ) := ∃ e ≤ f, Path w i j n e

theorem eligible (hw : 0 ≤ w) (i j f : ℕ) : ∃ n, Eligible w i j f n := by
  obtain ⟨n,_,h⟩ := free hw i j
  exact ⟨n,0,Nat.zero_le _,h⟩

def least (w : ℝ) (i j f : ℕ) :=
  if h : 0 ≤ w then Nat.find (eligible h i j f) else 0

theorem least_spec (hw : 0 ≤ w) (i j f : ℕ) : Eligible w i j f (least w i j f) := by
  rw [least,dif_pos hw]
  exact Nat.find_spec _

theorem least_lower (ht : 0 ≤ t) (hw : 0 ≤ w) (i j f : ℕ) :
    cost t w i j ≤ least w i j f + t*f := by
  obtain ⟨e,he,p⟩ := least_spec hw i j f
  exact (cost_le ht hw p).trans (by gcongr)

theorem least_upper (hw : 0 ≤ w) (s : Start w x a y) (p : Trace y u j z f) :
    least w (x%2^j) j f ≤ a+u := by
  have h : Path w x j (a+u) f := ⟨a,y,u,z,s,p,rfl⟩
  have hm : x ≡ x%2^j [MOD 2^j] := (Nat.mod_mod _ _).symm
  obtain ⟨n,e,g,hn,he⟩ := h.transfer hw hm
  rw [least,dif_pos hw]
  exact (Nat.find_min' _ (show Eligible w (x%2^j) j f n from ⟨e,he,g⟩)).trans hn

def phase (w : ℝ) (i j m : ℕ) := (3:ℝ)^m*(i+w)/2^j

def frac (w : ℝ) (i j m : ℕ) := phase w i j m - ⌊phase w i j m⌋₊

def fresh (w : ℝ) (i j m z : ℕ) := ⌊phase w i j m⌋₊ + 3^m*z

theorem frac_nonneg (hw : 0 ≤ w) (i j m : ℕ) : 0 ≤ frac w i j m :=
  sub_nonneg.mpr (Nat.floor_le (by unfold phase; positivity))

theorem frac_lt (w : ℝ) (i j m : ℕ) : frac w i j m < 1 := by
  unfold frac
  linarith only [Nat.lt_floor_add_one (phase w i j m)]

theorem recalibrate (w : ℝ) (a u i j z m : ℕ) (hm : m ≤ a+u) :
    3^(a+u-m)*((fresh w i j m z:ℝ) + frac w i j m) =
      slope u j*(3^a*((↑(i+2^j*z:ℕ):ℝ)+w)) := by
  have he : (3:ℝ)^(a+u-m)*3^m = 3^a*3^u := by rw [←pow_add,Nat.sub_add_cancel hm,pow_add]
  unfold fresh frac phase Density.slope
  push_cast
  field_simp
  linear_combination (i + 2^j*z + w) * he

theorem restart (w : ℝ) (x a u j m z : ℕ) (hm : m ≤ a+u)
    (h₁ : slope u j*(3^a*((x:ℝ)+w)) ≤ z)
    (h₂ : (z:ℝ) ≤ slope u j*(3^a*((x:ℝ)+w))+200) :
    Start (frac w (x%2^j) j m) (fresh w (x%2^j) j m (x/2^j)) (a+u-m) z := by
  rw [Start,recalibrate w a u _ _ _ m hm,Nat.mod_add_div]
  exact ⟨h₁,h₂⟩

theorem split_cost {t₁ t₂ : ℝ} (ht : 0 ≤ t₁) (ht' : 0 ≤ t₂)
    (hw : 0 ≤ w) (s : Start w x a y)
    (p : Trace y u j z f) {y' : ℕ} (q : Trace z v b y' g)
    (h₁ : slope u j*(3^a*((x:ℝ)+w)) ≤ z)
    (h₂ : (z:ℝ) ≤ slope u j*(3^a*((x:ℝ)+w))+200) :
    let i := x%2^j
    let m := least w i j f
    cost t₁ w i j + cost t₂ (frac w i j m) (fresh w i j m (x/2^j)) b ≤
      a+(u:ℝ)+v + t₁*f + t₂*g := by
  let i := x%2^j
  let m := least w i j f
  have hm : m ≤ a+u := least_upper hw s p
  have st := restart w x a u j m z hm h₁ h₂
  have path : Path (frac w i j m) (fresh w i j m (x/2^j)) b (a+u-m+v) g :=
    ⟨_,z,v,y',st,q,rfl⟩
  have h₃ := cost_le ht' (frac_nonneg hw i j m) path
  rw [Nat.cast_add,Nat.cast_sub hm,Nat.cast_add] at h₃
  change cost t₁ w i j + cost t₂ (frac w i j m) (fresh w i j m (x/2^j)) b ≤ _
  have h₄ : cost t₁ w i j ≤ m + t₁*f := least_lower ht hw i j f
  linarith only [h₃,h₄]

end Bounds.Aggregate
