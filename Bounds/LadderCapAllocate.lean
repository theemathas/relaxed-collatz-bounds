import Bounds.LadderVariableAllocate
import Bounds.LadderCapCount

/-!
# Allocation for arbitrary slowly increasing caps

Use the ordinary continuation at precision V proportional to the
square root of the exception budget. Scale the initial policy by
the ternary height constant B to fit the progression law.
-/

noncomputable section
namespace Bounds.Cap
open Variable Density Real

variable {E L B A V d c : ℝ} {z m u : ℕ}

theorem scaled (hB : 1≤B) (he : 100000*B ≤ E) (hl : E ≤ L) :
    ∃ m u : ℕ, 0 < m ∧ E ≤ 100000*B*u ∧ 50000*(u:ℝ) ≤ E ∧
      B*(((340*m^2*u:ℕ):ℝ)+1) ≤ L/2 ∧
      √(E*L) ≤ 200000*B*((m:ℝ)*u) := by
  have hp := zero_lt_one.trans_le hB
  have h₁ : 100000 ≤ E/B := (le_div_iff₀ hp).mpr he
  obtain ⟨m,u,hm,hu,hu',hb,hb',hs⟩ :=
    choose_front h₁ (div_le_div_of_nonneg_right hl hp.le)
  rw [div_mul_div_comm,←sq,sqrt_div (by
      have hh : 0 ≤ E := by linarith only [he,hB]
      exact mul_nonneg hh (hh.trans hl)),sqrt_sq hp.le] at hs
  refine ⟨m,u,hm,?_,?_,?_,?_⟩
  · linarith only [(div_le_iff₀ hp).mp hu]
  · exact hu'.trans (div_le_self (by linarith only [he,hB]) hB)
  · linarith only [(le_div_iff₀ hp).mp hb',mul_le_mul_of_nonneg_right hb hp.le,hB]
  linarith only [(div_le_iff₀ hp).mp hs]

theorem choose (ha : 1 ≤ A) (hb : 1 ≤ B) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ 10^50*A*B*c ≤ 1 ∧ 10^6*B*c ≤ d := by
  have hp := zero_lt_one.trans_le ha
  have hq := zero_lt_one.trans_le hb
  obtain ⟨t,ht,hh⟩ := exists_between (show 0 < min (1/(10^50*A*B)) (d/(10^6*B)) by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hh
  exact ⟨t,ht,by linarith only [(lt_div_iff₀ (by positivity)).mp h₁],
    by linarith only [(lt_div_iff₀ (by positivity)).mp h₂]⟩

theorem squeeze (he : 1 ≤ E) (hl : E ≤ L) (ha : 1 ≤ A)
    (hb : 1 ≤ B) (hv : 1 ≤ V) (hz : (z:ℝ) ≤ 2*V)
    (h : 10^50*A*B*V ≤ √E) :
    100000*B ≤ E ∧ V ≤ L ∧
      A*z^2 ≤ E/2 ∧
      B*(30+30*V+10^14*√(V*(2*L))+A*z^2+V*√L) ≤ √(E*L)/1600000 := by
  have hE := zero_lt_one.trans_le he
  have hL := hE.trans_le hl
  have hA := zero_lt_one.trans_le ha
  have hB := zero_lt_one.trans_le hb
  have hV := zero_lt_one.trans_le hv
  have h₁ : √E ≤ E := by
    linarith only [sq_sqrt hE.le,mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr he)
      (sqrt_nonneg E)]
  have h₂ : 10^50*(B*V) ≤ √E := by
    linarith only [h,mul_le_mul_of_nonneg_right ha (show 0 ≤ B*V by positivity)]
  have h₃ : V ≤ √E := by
    linarith only [h₂,mul_le_mul_of_nonneg_right hb hV.le,hV]
  have h₄ : B*(A*z^2) ≤ E/10^40 := by
    linarith only [mul_le_mul_of_nonneg_right h hV.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hz 2)
        (show 0 ≤ B*A by positivity),hE,
      mul_le_mul_of_nonneg_left h₃ (sqrt_nonneg E),sq_sqrt hE.le]
  have h₅ : 10^50*(B*V)*√L ≤ √(E*L) := by
    rw [sqrt_mul hE.le]
    exact mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg _)
  have h₆ : √(V*(2*L)) ≤ 2*V*√L := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt hL.le]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hV.le) hL.le,
      mul_nonneg hV.le hL.le]
  have h₇ : E ≤ √(E*L) := Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul_of_nonneg_left hl hE.le)
  have h₈ : B*V ≤ B*V*√L := le_mul_of_one_le_right (by positivity)
    (Real.one_le_sqrt.mpr (he.trans hl))
  refine ⟨by linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hv hB.le,hB],
    h₃.trans (h₁.trans hl),?_,?_⟩
  · linarith only [h₄,mul_le_mul_of_nonneg_right hb (show 0 ≤ A*z^2 by positivity),hE]
  linarith only [h₄,h₅,h₈,mul_le_mul_of_nonneg_left h₆ hB.le,h₇,hE,
    mul_le_mul_of_nonneg_left hv hB.le]

theorem raw {N : ℕ} {U a K : ℝ}
    (law : Law B U a K) (hB : 1 ≤ B) (ha : 0<a) (hK : 0<K)
    (fin : Terminal A) (hA : 1≤A)
    (hd : 0 < d) (f : ∀ m u N : ℕ, 0 < m →
      mass N (fun x => ¬ Variable.Front m u x) ≤ ((N:ℝ)+2^(340*m^2*u))*exp (-d*u/8))
    (hN : 0<N) (hl : L=log N) (he : 1 ≤ E) (hL : E ≤ L)
    (hv : U ≤ V) (hv' : 1 ≤ V)
    (h : 10^50*A*B*V ≤ √E) (h' : 10^6*B*V ≤ d*√E) :
    mass N (fun x => ¬ Success E (V*√L) x) ≤
      (N:ℝ)*(6*exp (-V)+2*K*(exp (-a*V)+exp (-V)+2/L)) := by
  let z := ⌈V⌉₊
  have hz : V ≤ (z:ℝ) := Nat.le_ceil _
  have hz' : (z:ℝ) ≤ 2*V := by
    linarith only [hv',show (z:ℝ) < V+1 from Nat.ceil_lt_add_one (zero_le_one.trans hv')]
  obtain ⟨hE,hv'',ht,hs⟩ := squeeze he hL hA hB hv' hz' h
  obtain ⟨m,u,hm,hu,hu',hb,hu''⟩ := scaled hB hE hL
  have hp := zero_lt_one.trans_le hB
  have h₁ : √E ≤ E := by
    linarith only [sq_sqrt (zero_le_one.trans he),
      mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr he) (sqrt_nonneg E)]
  have h₂ : -d*u/8 ≤ -V := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h',mul_le_mul_of_nonneg_left (h₁.trans hu) hd.le,
      mul_nonneg hp.le (zero_le_one.trans hv')]
  refine estimate law hB ha hK fin hN hl (he.trans hL) hv hv' hv'' hz hb
    (by linarith only [ht,hu',he]) ?_ ?_
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hs,hu'']
  apply le_trans (f m u _ hm)
  push_cast
  apply le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₂) (by positivity))
  exact le_of_eq (by ring)

#print axioms raw
end Bounds.Cap
