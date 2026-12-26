import Bounds.ProgressionResidue
import Bounds.LadderPriceLowerCore

/-! Test all possible marks after the prescribed binary suffix. The
projection uses a union bound over the operation counts and the
affine error. It allows adversarial, input-dependent choices. -/

noncomputable section
namespace Bounds.Progression
open Density Real Finset
open scoped Classical

def start (B y : ℕ) := 2^B*(y+1)-1

def Bad (t p : ℝ) (B h T y : ℕ) :=
  ∃ a b z e : ℕ, Mark (start B y) a b z e ∧ B ≤ b ∧ a+b ≤ T ∧
    2*2^h ≤ z ∧ Price.Cut t p h z

variable {M R B a b e y z T h k j : ℕ} {t p : ℝ}

theorem cut_mod (ht : 0 ≤ t) (q : Price.Cut t p h z) : Price.Cut t p h (z%2^h) := by
  obtain ⟨b,hb,h₁,h₂⟩ := q
  refine ⟨b,hb,h₁,?_⟩
  have hm : z%2^h ≡ z [MOD 2^h] := Nat.mod_mod _ _
  rwa [Price.A_modEq t ht (hm.of_dvd (pow_dvd_pow 2 hb))]

theorem shifted {m i x : ℕ} (hi : i ≤ m) :
    x%m = ((x+i)%m+(m-i))%m := by
  rw [Nat.mod_add_mod,add_assoc,Nat.add_sub_of_le hi,Nat.add_mod_right]

theorem mass_shifted (hs : Separate M R) (hm : 100 ≤ M) (ha : a ≤ R) (hk : k+h ≤ R)
    (hh : h ≤ M/20) (hl : 2^k ≤ 3^a*2^(M-h)) (ht : 0 ≤ t)
    (B : ℕ) (hj : j ≤ 2^h) :
    mass (2^M) (fun y => Price.Cut t p h (value B a k y+j)) ≤
      mass (2^h) (Price.Cut t p h)*(20*2^(M-h)) := by
  apply mass_fibres (fun u y => value B a k y%2^h = (u+(2^h-j))%2^h)
  · intro x _ hq
    exact ⟨_,Nat.mod_lt _ (by positivity),cut_mod ht hq,shifted hj⟩
  intro u _
  exact residue hs hm ha hk hh hl B _

theorem start_le (B : ℕ) (hy : y < 2^M) : start B y ≤ 2^B*2^M :=
  (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hy)

theorem mark_offset (q : Mark (start B y) a (B+k) z e) :
    ∃ j ≤ a, z = value B a k y+j := by
  let x := start B y
  have h₁ : (value B a k y:ℝ) ≤ slope a (B+k)*x := by
    rw [Density.slope,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.div_mul_le_self (3^a*x) (2^(B+k)))
  have h₂ : slope a (B+k)*x < (value B a k y:ℝ)+1 := by
    rw [Density.slope,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    have h := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^(B+k))).mp
      (Nat.lt_succ_self (3^a*x/2^(B+k)))
    exact_mod_cast h
  have hl : value B a k y ≤ z := by exact_mod_cast h₁.trans q.path.lower
  have hh : z < value B a k y + 1 + a := by
    exact_mod_cast q.upper.trans_lt (add_lt_add_left h₂ (a:ℝ))
  exact ⟨z-value B a k y,by omega,by omega⟩

theorem capacity (hy : y < 2^M) (hh : h ≤ M) (ha : a ≤ 2^h)
    (hz : 2*2^h ≤ z) (q : Mark (start B y) a (B+k) z e) :
    2^k ≤ 3^a*2^(M-h) := by
  have h₁ : (2:ℝ)^h ≤ slope a (B+k)*start B y := by
    have ha' : (a:ℝ) ≤ 2^h := by exact_mod_cast ha
    have hz' : 2*(2:ℝ)^h ≤ z := by exact_mod_cast hz
    linarith only [q.upper,ha',hz']
  have h₂ : (2:ℝ)^h ≤ slope a (B+k)*(2^B*2^M) :=
    h₁.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast start_le B hy) (slope_pos _ _).le)
  rw [Density.slope,div_mul_eq_mul_div,le_div_iff₀ (by positivity),pow_add] at h₂
  have h₃ : (2:ℝ)^k ≤ 3^a*2^(M-h) := by
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^h*2^B by positivity)
    have h₄ : (2:ℝ)^(M-h)*2^h = 2^M := pow_sub_mul_pow _ hh
    linarith only [h₂,congrArg (fun z : ℝ => 3^a*2^B*z) h₄]
  exact_mod_cast h₃

def site (t p : ℝ) (M B h a k j y : ℕ) :=
  2^k ≤ 3^a*2^(M-h) ∧ Price.Cut t p h (value B a k y+j)

theorem mass_bad (hs : Separate M R) (hm : 100 ≤ M) (hr : T+h ≤ R)
    (hh : h ≤ M/20) (ht : 0 ≤ t) (hT : T ≤ 2^h) (B : ℕ) :
    mass (2^M) (Bad t p B h T) ≤
      ((T:ℝ)+1)^3*(mass (2^h) (Price.Cut t p h)*(20*2^(M-h))) := by
  let W := mass (2^h) (Price.Cut t p h)*(20*2^(M-h))
  let F := site t p M B h
  have h₁ (a k j : ℕ) (ha : a < T+1) (hk : k < T+1) (hj : j < T+1) :
      mass (2^M) (F a k j) ≤ W := by
    by_cases hl : 2^k ≤ 3^a*2^(M-h)
    · exact (mass_mono le_rfl (Q:=fun y => Price.Cut t p h (value B a k y+j))
        (fun _ _ hq => hq.2)).trans
        (mass_shifted hs hm (by omega) (by omega) hh hl ht B (by omega))
    rw [mass_zero (fun _ _ hq => hl hq.1)]
    exact mul_nonneg (mass_nonneg ..) (by positivity)
  let G := fun a k y => ∃ j < T+1, F a k j y
  have h₂ (a k : ℕ) (ha : a < T+1) (hk : k < T+1) :
      mass (2^M) (G a k) ≤ ((T+1:ℕ):ℝ)*W :=
    mass_bind (F a k) (fun _ _ q => q) (fun j hj => h₁ a k j ha hk hj)
  let H := fun a y => ∃ k < T+1, G a k y
  have h₃ (a : ℕ) (ha : a < T+1) :
      mass (2^M) (H a) ≤ ((T+1:ℕ):ℝ)*(((T+1:ℕ):ℝ)*W) :=
    mass_bind (G a) (fun _ _ q => q) (fun k hk => h₂ a k ha hk)
  apply le_trans (mass_bind H _ h₃)
  · unfold W
    push_cast
    exact le_of_eq (by ring)
  intro y hy q
  obtain ⟨a,b,z,e,m,hb,hT',hz,hq⟩ := q
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨j,hj,rfl⟩ := mark_offset m
  exact ⟨a,by omega,k,by omega,j,by omega,capacity hy (by omega) (by omega) hz m,hq⟩

end Bounds.Progression
