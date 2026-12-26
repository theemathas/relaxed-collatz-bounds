import Bounds.PrefixResidue

/-! Simultaneous dyadic tests at all sufficiently late records.
The prefix through B halvings may depend on the entire input. -/
noncomputable section
namespace Bounds.Prefix
open Density Real Finset Progression
open scoped Classical

def Bad (P : ℕ → Prop) (A B d h T y : ℕ) :=
  ∃ a b z e : ℕ, Mark (input A B d y) a b z e ∧ B ≤ b ∧ a+b ≤ T ∧
    2*2^h ≤ z ∧ P z

variable {M R B A d a b e y z T h k j : ℕ} {P : ℕ → Prop}

theorem mass_shifted (hs : Separate M R) (hm : 100 ≤ M) (ha : a+A ≤ R) (hk : k+h ≤ R)
    (hh : h ≤ M/20) (hl : 2^k ≤ 3^(a+A)*2^(M-h)) (ht : ∀ z, P z → P (z%2^h))
    (B d : ℕ) (hj : j ≤ 2^h) :
    mass (2^M) (fun y => P (proj A B d a k y+j)) ≤
      mass (2^h) P*(20*2^(M-h)) := by
  apply mass_fibres (fun u y => proj A B d a k y%2^h = (u+(2^h-j))%2^h)
  · intro x _ hq
    exact ⟨_,Nat.mod_lt _ (by positivity),ht _ hq,shifted hj⟩
  intro u _
  exact residue hs hm ha hk hh hl B d _

theorem input_le (hd : d ≤ 2^B*3^A) (hy : y < 2^M) :
    input A B d y ≤ 2^B*(3^A*2^M) := by
  rw [input,←mul_assoc,← mul_assoc]
  exact (Nat.add_le_add_right hd _).trans (by
    rw [add_comm,←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hy)

theorem mark_offset (q : Mark (input A B d y) a (B+k) z e) :
    ∃ j ≤ a, z = proj A B d a k y+j := by
  let x := input A B d y
  have h₁ : (proj A B d a k y:ℝ) ≤ slope a (B+k)*x := by
    rw [Density.slope,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.div_mul_le_self (3^a*x) (2^(B+k)))
  have h₂ : slope a (B+k)*x < (proj A B d a k y:ℝ)+1 := by
    rw [Density.slope,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    have h := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^(B+k))).mp
      (Nat.lt_succ_self (3^a*x/2^(B+k)))
    exact_mod_cast h
  have hl : proj A B d a k y ≤ z := by exact_mod_cast h₁.trans q.path.lower
  have hh : z < proj A B d a k y + 1 + a := by
    exact_mod_cast q.upper.trans_lt (add_lt_add_left h₂ (a:ℝ))
  exact ⟨z-proj A B d a k y,by omega,by omega⟩

theorem capacity (hd : d ≤ 2^B*3^A) (hy : y < 2^M) (hh : h ≤ M) (ha : a ≤ 2^h)
    (hz : 2*2^h ≤ z) (q : Mark (input A B d y) a (B+k) z e) :
    2^k ≤ 3^(a+A)*2^(M-h) := by
  have h₁ : (2:ℝ)^h ≤ slope a (B+k)*input A B d y := by
    have ha' : (a:ℝ) ≤ 2^h := by exact_mod_cast ha
    have hz' : 2*(2:ℝ)^h ≤ z := by exact_mod_cast hz
    linarith only [q.upper,ha',hz']
  have h₂ : (2:ℝ)^h ≤ slope a (B+k)*(2^B*(3^A*2^M)) :=
    h₁.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast input_le hd hy) (slope_pos _ _).le)
  rw [Density.slope,div_mul_eq_mul_div,le_div_iff₀ (by positivity),pow_add] at h₂
  have h₃ : (2:ℝ)^k ≤ 3^(a+A)*2^(M-h) := by
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^h*2^B by positivity)
    have h₄ : (2:ℝ)^(M-h)*2^h = 2^M := pow_sub_mul_pow _ hh
    rw [pow_add (3:ℝ)]
    linarith only [h₂,congrArg (fun z : ℝ => 3^a*3^A*2^B*z) h₄]
  exact_mod_cast h₃

def site (P : ℕ → Prop) (A B d M h a k j y : ℕ) :=
  2^k ≤ 3^(a+A)*2^(M-h) ∧ P (proj A B d a k y+j)

theorem mass_bad (hs : Separate M R) (hm : 100 ≤ M) (hr : T+h+A ≤ R)
    (hh : h ≤ M/20) (ht : ∀ z, P z → P (z%2^h)) (hT : T ≤ 2^h) (hd : d ≤ 2^B*3^A) :
    mass (2^M) (Bad P A B d h T) ≤
      ((T:ℝ)+1)^3*(mass (2^h) P*(20*2^(M-h))) := by
  let W := mass (2^h) (P)*(20*2^(M-h))
  let F := site P A B d M h
  have h₁ (a k j : ℕ) (ha : a < T+1) (hk : k < T+1) (hj : j < T+1) :
      mass (2^M) (F a k j) ≤ W := by
    by_cases hl : 2^k ≤ 3^(a+A)*2^(M-h)
    · exact (mass_mono le_rfl (Q:=fun y => P (proj A B d a k y+j))
        (fun _ _ hq => hq.2)).trans
        (mass_shifted hs hm (by omega) (by omega) hh hl ht B d (by omega))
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
  exact ⟨a,by omega,k,by omega,j,by omega,capacity hd hy (by omega) (by omega) hz m,hq⟩

theorem rare_at {c : ℝ} (hs : Separate M R) (hm : 100 ≤ M) (hr : T+h+A ≤ R)
    (hh : h ≤ M/20) (ht : ∀ z, P z → P (z%2^h)) (hT : T ≤ 2^h)
    (hb : mass (2^h) P ≤ ((2:ℝ)^h+2^h)*exp (-c*h))
    (he : 40*((T:ℝ)+1)^3 ≤ exp (c/2*h)) (hd : d ≤ 2^B*3^A) :
    mass (2^M) (Bad P A B d h T) ≤ (2:ℝ)^M*exp (-(c/2)*h) := by
  have hu := mass_bad hs hm hr hh ht hT hd
  apply hu.trans
  have hl : (2:ℝ)^(M-h)*2^h = 2^M := pow_sub_mul_pow _ (by omega : h ≤ M)
  calc
    _ ≤ ((T:ℝ)+1)^3*(((2:ℝ)^h+2^h)*exp (-c*h)*(20*2^(M-h))) := by gcongr
    _ = 2^M*(40*((T:ℝ)+1)^3*exp (-c*h)) := by
      rw [←hl]
      ring
    _ ≤ 2^M*(exp (c/2*h)*exp (-c*h)) := by gcongr
    _ = _ := by rw [←exp_add,show c/2*h+-c*h = -(c/2)*h by ring]

end Bounds.Prefix
