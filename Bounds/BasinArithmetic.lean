import Bounds.BasinProgress

/-!
# From odd ternary classes to mixed binary and ternary classes

Removing one parity bit preserves the condition that the remainder
is below the step of the progression. This lets us strip all fixed
binary digits, then sum the ternary estimate over trailing zeros.
-/
noncomputable section
namespace Bounds.Basin
open Real Density Resample Finset Prefix Filter
open scoped Classical

variable {x y a e N T b : ℕ} {P : ℕ → Prop} {ε : ℝ}

theorem Stable.double (hp : Stable P) (x : ℕ) : P (2*x) ↔ P x :=
  (hp _).symm.trans (by simp [ordinary])

private theorem pair_class (ha : a < 3^e) (hp : Stable P) :
    ∃ u v : ℕ, u < 3^e ∧ v < 3^e ∧ ∀ i : ℕ,
      units (P (3^e*(2*i)+a)) + units (P (3^e*(2*i+1)+a)) =
        units (P (3^e*i+u)) + units (P (2*(3^e*i+v)+1)) := by
  obtain ⟨k,hk⟩ : Odd (3^e:ℕ) := Odd.pow (show Odd (3:ℕ) from ⟨1,rfl⟩)
  by_cases h : a%2=0
  · refine ⟨a/2,(3^e+a)/2,by omega,by omega,?_⟩
    intro i
    rw [show 3^e*(2*i)+a = 2*(3^e*i+a/2) by ring_nf;omega,
      show 3^e*(2*i+1)+a=2*(3^e*i+(3^e+a)/2)+1 by ring_nf;omega]
    simp only [units,hp.double]
  refine ⟨(3^e+a)/2,a/2,by omega,by omega,?_⟩
  intro i
  rw [show 3^e*(2*i)+a = 2*(3^e*i+a/2)+1 by ring_nf;omega,
    show 3^e*(2*i+1)+a=2*(3^e*i+(3^e+a)/2) by ring_nf;omega,add_comm]
  simp only [units,hp.double]

def classMass (N e a : ℕ) (P : ℕ → Prop) := mass N (fun i => P (3^e*i+a))

private theorem class_even (N : ℕ) (ha : a < 3^e) (hp : Stable P) :
    ∃ u v : ℕ, u < 3^e ∧ v < 3^e ∧
      classMass (2*N) e a P = classMass N e u P +
        mass N (fun i => P (2*(3^e*i+v)+1)) := by
  obtain ⟨u,v,hu,hv,h⟩ := pair_class ha hp
  refine ⟨u,v,hu,hv,?_⟩
  rw [classMass,classMass,mass_eq,mass_eq,mass_eq,sum_even_odd,
    ←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl (fun i _ => h i)

private theorem class_extra (N : ℕ) (ha : a < 3^e) (hp : Stable P) :
    ∃ (u v : ℕ) (r : ℝ), u < 3^e ∧ v < 3^e ∧ |r| ≤ 1 ∧
    classMass N e a P - density P * N =
      (classMass (N/2) e u P - density P * (↑(N/2:ℕ):ℝ)) +
      (mass (N/2) (fun i => P (2*(3^e*i+v)+1)) - density P * (↑(N/2:ℕ):ℝ)) + r := by
  let m := N/2
  obtain ⟨u,v,hu,hv,h⟩ := class_even m ha hp
  have he : N=2*m ∨ N=2*m+1 := by unfold m;omega
  rcases he with he|he
  · refine ⟨u,v,0,hu,hv,by norm_num,?_⟩
    conv_lhs => rw [he,h]
    push_cast
    unfold m
    ring
  refine ⟨u,v,(if P (3^e*(2*m)+a) then 1 else 0)-density P,hu,hv,?_,?_⟩
  · obtain ⟨h₁,h₂⟩ := bounds hp
    split <;> apply abs_le.mpr <;> constructor <;> linarith
  have hh : classMass (2*m+1) e a P = classMass (2*m) e a P +
      (if P (3^e*(2*m)+a) then 1 else 0) := by
    rw [classMass,classMass,mass_eq,mass_eq,sum_range_succ]
  conv_lhs => rw [he,hh,h]
  push_cast
  unfold m
  ring

theorem class_count (he : 0 ≤ ε) (ht : 1 ≤ ε*T) (hp : Stable P)
    (h : ∀ n ≥ T, ∀ v < 3^e, |oddClass P n e v-density P| ≤ ε)
    (N : ℕ) (ha : a < 3^e) :
    |classMass N e a P - density P*N| ≤ 2*ε*N + 2*T + 1 := by
  induction N using Nat.strong_induction_on generalizing a with
  | h N ih =>
    have hc := bounds hp
    by_cases hn : N < 2*T ∨ N < 2
    · apply abs_le.mpr
      have hl := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) N) hc.2
      have h₀ : (N:ℝ) ≤ 2*T+1 := by exact_mod_cast (show N ≤ 2*T+1 by omega)
      unfold classMass
      constructor <;> linarith only [mass_le N (fun i => P (3^e*i+a)),
        mass_nonneg N (fun i => P (3^e*i+a)),hl,h₀,
        mul_nonneg hc.1 (Nat.cast_nonneg (α:=ℝ) N),show 0 ≤ ε*N by positivity]
    let m := N/2
    have hm : 0 < m := by unfold m;omega
    have hm' : T ≤ m := by unfold m;omega
    obtain ⟨u,v,r,hu,hv,hr,h'⟩ := class_extra N ha hp
    have hs := ih m (by unfold m;omega) hu
    have ho := mul_le_mul_of_nonneg_right (h m hm' v hv) (Nat.cast_nonneg (α:=ℝ) m)
    have hx := abs_mul (oddClass P m e v-density P) (m:ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)] at hx
    rw [←hx,sub_mul,oddClass,div_mul_cancel₀ _ (by positivity)] at ho
    have hml : 2*(m:ℝ) ≤ N := by exact_mod_cast (show 2*m≤N by unfold m;omega)
    have htm := ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hm') he)
    rw [h']
    apply (abs_add_le _ _).trans
    apply le_trans (add_le_add (abs_add_le _ _) hr)
    linarith only [hs,ho,htm,mul_le_mul_of_nonneg_left hml he]

theorem strip (ha : a < 2^b*3^e) (hp : Stable P) :
    ∃ j r : ℕ, j ≤ b+e ∧ r < 3^j ∧
      ∀ i : ℕ, P (2^b*3^e*i+a) ↔ P (3^j*i+r) := by
  induction b generalizing e a with
  | zero =>
    refine ⟨e,a,by omega,by simpa using ha,fun i => ?_⟩
    simp
  | succ b ih =>
    rw [pow_succ',mul_assoc] at ha
    by_cases h : a%2=0
    · obtain ⟨j,r,hj,hr,h'⟩ := ih (e:=e) (a:=a/2) (by omega)
      refine ⟨j,r,by omega,hr,?_⟩
      intro i
      rw [show 2^(b+1)*3^e*i+a = 2*(2^b*3^e*i+a/2) by rw [pow_succ'];ring_nf;omega,
        hp.double,h' i]
    obtain ⟨j,r,hj,hr,h'⟩ := ih (e:=e+1) (a:=(3*a+1)/2)
      (by rw [pow_succ,←mul_assoc];omega)
    refine ⟨j,r,by omega,hr,?_⟩
    intro i
    have ho : (2^(b+1)*3^e*i+a)%2 ≠ 0 := by rw [pow_succ',mul_assoc,mul_assoc];omega
    have hu : ordinary (2^(b+1)*3^e*i+a)=2*(2^b*3^(e+1)*i+(3*a+1)/2) := by
      rw [ordinary,if_neg ho,pow_succ',pow_succ]
      ring_nf
      omega
    rw [←hp (2^(b+1)*3^e*i+a),hu,hp.double,h' i]

end Bounds.Basin
