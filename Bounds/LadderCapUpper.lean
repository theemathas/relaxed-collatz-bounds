import Bounds.LadderCapAllocate
import Bounds.LadderVariableUpper

/-!
# Saving at every cap

Above a log-logarithmic threshold a direct record projection is precise.
Below it, average over ternary progressions. The residual inverse-logarithmic
term is then exponentially small in the square root of the cap.
-/

noncomputable section
namespace Bounds.Cap
open Variable Density Real Finset
open scoped Classical

variable {L V a K R : ℝ}

theorem absorb (hL : 0 < L) (hK : 0 < K) (hr : R ≤ 1+log L) (hr' : R ≤ V)
    (hr'' : R ≤ a*V) :
    6*exp (-V)+2*K*(exp (-a*V)+exp (-V)+2/L) ≤
      (6+2*K*(2+2*exp 1))*exp (-R) := by
  have h₁ : exp (-V) ≤ exp (-R) := exp_le_exp.mpr (by linarith only [hr'])
  have h₂ : exp (-a*V) ≤ exp (-R) := exp_le_exp.mpr (by linarith only [hr''])
  have h₃ : 1/L ≤ exp 1*exp (-R) := by
    rw [←exp_add,one_div,←exp_log hL,←exp_neg]
    apply exp_le_exp.mpr
    linarith only [hr]
  rw [show (2:ℝ)/L = 2*(1/L) by ring]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₁ hK.le,
    mul_le_mul_of_nonneg_left h₂ hK.le,mul_le_mul_of_nonneg_left h₃ hK.le]

theorem upper (h : Progress.StrongLaw) :
    ∃ c K : ℝ, 0<c ∧ 0<K ∧ ∀ (N : ℕ) (E : ℝ), 1 ≤ E → E ≤ log N →
      mass N (fun x => ¬ Success E (c*√(E*log N)) x) ≤ N*K*exp (-c*√E) := by
  obtain ⟨B,U,a,K,hB,hU,ha,hK,hp⟩ := h
  obtain ⟨A,hA,fin⟩ := terminal
  obtain ⟨d,hd,_,f⟩ := front_mass
  obtain ⟨t,ht,hh,hh'⟩ := choose hA hB hd
  obtain ⟨q,hq,hg⟩ := mass_upper
  let c := min (min t (a*t)) (min q (1/100000000))
  let D := 6+2*K*(2+2*exp 1)
  let C := 8+exp U+D
  have hc : 0<c := by unfold c; positivity
  have hC : 0<C := by unfold C D; positivity
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := show (c ≤ t ∧ c ≤ a*t) ∧ c ≤ q ∧ c ≤ 1/100000000 from
    ⟨le_min_iff.mp (min_le_left _ _),le_min_iff.mp (min_le_right _ _)⟩
  have hD : 0<D := by unfold D; positivity
  refine ⟨c,C,hc,hC,?_⟩
  intro N E he hL
  have hN : 0 < N := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,log_zero] at hL
    linarith
  let L := log (N:ℝ)
  let R := c*√E
  let V := t*√E
  have hl : 0 < L := zero_lt_one.trans_le (he.trans hL)
  have hr : R ≤ V := mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg _)
  have hq' : R ≤ q*√E := mul_le_mul_of_nonneg_right h₃ (sqrt_nonneg _)
  rw [neg_mul]
  rcases le_total R U with hru|hru
  · apply (mass_le ..).trans
    rw [mul_assoc]
    apply le_mul_of_one_le_right (by positivity : 0 ≤ (N:ℝ))
    have hu : exp U ≤ C := by unfold C; linarith only [hD]
    apply le_trans _ (mul_le_mul_of_nonneg_right hu (exp_pos _).le)
    rw [←exp_add]
    exact one_le_exp (by linarith only [hru])

  rcases le_total (1+log L) R with hroom|hroom
  · have hs : c*√(E*log N) ≤ √(E*log N)/100000000 := by
      linarith only [mul_le_mul_of_nonneg_right h₄ (sqrt_nonneg (E*log N))]
    apply le_trans (mass_mono le_rfl (Q:=fun x => ¬ Success E (√(E*log N)/100000000) x)
      (fun _ _ hb hg' => hb (hg'.weaken le_rfl hs)))
    apply (hg N E he hL (hroom.trans hq')).trans
    have h₅ : 8 ≤ C := by unfold C; linarith only [exp_pos U,hD]
    rw [mul_comm 8 (N:ℝ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg _))
      (exp_le_exp.mpr (by linarith only [hq',hU,hru])) (exp_pos _).le (by positivity)
  have h₅ : 10^50*A*B*V ≤ √E := by
    unfold V
    linarith only [mul_le_mul_of_nonneg_right hh (sqrt_nonneg E)]
  have h₆ : 10^6*B*V ≤ d*√E := by
    unfold V
    linarith only [mul_le_mul_of_nonneg_right hh' (sqrt_nonneg E)]
  have h₇ : R ≤ a*V := by
    unfold R V
    linarith only [mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg E)]
  have h₈ : D ≤ C := by unfold C; linarith only [exp_pos U]
  have hs : c*√(E*log N) ≤ V*√(log N) := by
    rw [sqrt_mul (zero_le_one.trans he),←mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (sqrt_nonneg _)
  apply le_trans (mass_mono le_rfl (Q:=fun x => ¬ Success E (V*√(log N)) x)
    (fun _ _ hb hg' => hb (hg'.weaken le_rfl hs)))
  have h₉ := hru.trans hr
  apply (raw hp hB ha hK fin hA hd f hN rfl he hL h₉ (hU.trans h₉) h₅ h₆).trans
  rw [mul_assoc (N:ℝ) C]
  exact mul_le_mul_of_nonneg_left ((absorb hl hK hroom hr h₇).trans
    (mul_le_mul_of_nonneg_right h₈ (exp_pos _).le)) (Nat.cast_nonneg _)

#print axioms upper
end Bounds.Cap
