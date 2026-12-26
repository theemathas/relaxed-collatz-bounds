import Bounds.CouplingSum

/-! A uniform exponential-moment bound for ordinary Collatz on a
family of starts, charging each initial factor of three as one up.
The selected start can use all of the random bits. -/
noncomputable section
namespace Bounds.Coupling
open Real Finset Density

variable {t K w : ℝ} {a x y : ℕ}

private theorem round (hw : 0 ≤ w)
    (hl : (3:ℝ)^a*((x:ℝ)+w) ≤ y)
    (hu : (y:ℝ) ≤ 3^a*((x:ℝ)+w)+200) :
    ∃ j < 201, y = ⌈(3:ℝ)^a*w⌉₊+j+3^a*x := by
  have h₀ : ((3^a*x:ℕ):ℝ) = (3:ℝ)^a*x := by push_cast; rfl
  have h₁ : ⌈(3:ℝ)^a*w⌉₊+(3^a*x) ≤ y := by
    rw [← Nat.ceil_add_natCast (by positivity),Nat.ceil_le,h₀]
    linarith
  have h₂ : y ≤ ⌈(3:ℝ)^a*w⌉₊+200+(3^a*x) := by
    exact_mod_cast (show (y:ℝ) ≤ (⌈(3:ℝ)^a*w⌉₊:ℝ)+200+3^a*x by
      linarith only [hu,Nat.le_ceil ((3:ℝ)^a*w)])
  exact ⟨y-(⌈(3:ℝ)^a*w⌉₊+3^a*x),by omega,by omega⟩

private theorem ordinary_scale (b : ℕ) (t : ℝ) :
    exp (t*(b:ℝ)/2) * half (exp (-t)) ^ b ≤ exp (t^2/8*b) := by
  have h : exp (t/2)*half (exp (-t)) = cosh (t/2) := by
    rw [half,cosh_eq,← mul_div_assoc,mul_add,mul_one,← exp_add,show t/2+-t=-(t/2) by ring]
  rw [show t*(b:ℝ)/2=b*(t/2) by ring,mul_comm (t^2/8),exp_nat_mul,exp_nat_mul,
    ←mul_pow,h,show t^2/8=(t/2)^2/2 by ring]
  exact pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) _

/-- Uniformly bounded normalized exponential moments on the entire
family. No independence between the initial states is used. -/
theorem family : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (b : ℕ) (w t : ℝ), 0 ≤ w → w < 1 → 0 < t → ∀ F : ℕ → ℝ,
      (∀ x : ℕ, ∃ a y : ℕ, (3:ℝ)^a*((x:ℝ)+w) ≤ y ∧
        (y:ℝ) ≤ 3^a*((x:ℝ)+w)+200 ∧ F x ≤ exp (t*((b:ℝ)/2-a-ups b y))) →
      avg b F ≤ exp (C*(1+t^2*b)) := by
  obtain ⟨K,hk,h⟩ := variation
  have hk₀ : 0 < K := by linarith
  refine ⟨1000*K,by linarith,?_⟩
  intro b w t hw _ ht F hf
  by_cases hs : 1 ≤ 1000*K*t
  · rw [← avg_const b (exp _)]
    apply avg_mono
    intro x
    obtain ⟨a,y,_,_,hx⟩ := hf x
    apply hx.trans
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ t*b by positivity),
      mul_nonneg ht.le (Nat.cast_nonneg (α:=ℝ) a),
      mul_nonneg ht.le (Nat.cast_nonneg (α:=ℝ) (ups b y)),
      show 0 ≤ t*b by positivity,hk₀]
  let q := exp (-t)
  have hq : 0 ≤ q := (exp_pos _).le
  have hu : q ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have ht' : t < 0.001 := by nlinarith
  have h₁ : 1-q ≤ t := by unfold q;linarith only [add_one_le_exp (-t)]
  have hp : Local q K := h q (by linarith) hu (by
    linarith only [hs,mul_le_mul_of_nonneg_right h₁ hk₀.le])
  let T (x : ℕ) := tile w q b 0 0 x + ∑ i ∈ range (b+1), layer w q b i x
  have ht₁ : avg b F ≤ exp (t*(b:ℝ)/2)*avg b T := by
    rw [←avg_mul]
    apply avg_mono
    intro x
    obtain ⟨a,y,hl,hu',hx⟩ := hf x
    obtain ⟨j,hj,rfl⟩ := round hw hl hu'
    apply hx.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (tile_bound (w:=w) (a:=a) hq hu hj)
      (exp_pos _).le)
    unfold tile q
    rw [←exp_nat_mul,←exp_add,Nat.cast_add]
    exact le_of_eq (by congr 1;ring)
  apply ht₁.trans
  apply (mul_le_mul_of_nonneg_left (total hw hq hk hp b) (exp_pos _).le).trans
  rw [mul_left_comm]
  apply (mul_le_mul (show 1+202*K ≤ exp (202*K) by linarith only [add_one_le_exp (202*K)])
    (ordinary_scale b t) (by have := half_pos hq; positivity) (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp]
  linarith only [hk,mul_le_mul_of_nonneg_right hk (show 0 ≤ t^2*b by positivity),
    show 0 ≤ t^2*b by positivity]

end Bounds.Coupling
