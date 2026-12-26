import Bounds.RothAux
import Bounds.RothChoose
import Bounds.RidoutWeights
import Bounds.RidoutUpper

/-! The auxiliary polynomial comparison with explicit height uniform
in the dimension and the box. Binomial jets only cost a factor 2^d
per coordinate. Absorb their coefficients before clearing denominators. -/

noncomputable section
namespace Bounds.Roth
open Finset Real Ridout
open scoped Classical

variable {n r s C K : ℕ} {d M : Fin n → ℕ} {L ε : ℝ}

private def transform (c : Box d → ℤ) (j : Fin n → ℕ) (v : Box d) : ℤ :=
  c v * (∏ i, Nat.choose (v i).val (j i) : ℕ)

private lemma transform_bound {c : Box d → ℤ} (hc : ∀ v, (c v).natAbs ≤ boxBound d)
    (j : Fin n → ℕ) (v : Box d) :
    (transform c j v).natAbs ≤ boxBound d * 2^(∑ i, d i) := by
  unfold transform
  rw [Int.natAbs_mul, Int.natAbs_natCast, ← prod_pow_eq_pow_sum]
  refine Nat.mul_le_mul (hc v) (prod_le_prod' ?_)
  intro i _
  exact (Nat.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (v i).isLt))

private lemma transform_value (c : Box d → ℤ) (j : Fin n → ℕ) (x : Fin n → ℚ) :
    valAt (transform c j) 0 x = value c j x := by
  simp [valAt, transform, value, mon, prod_mul_distrib, mul_assoc]

private lemma sizes (d : Fin n → ℕ) :
    (boxBound d : ℝ) ≤ exp (4*(1+∑ i, (d i:ℝ))) ∧
    ((Fintype.card (Box d):ℝ) * ((Fintype.card (Box d):ℝ) *
       (((boxBound d * 2^(∑ i, d i):ℕ):ℝ) * amplitude d 0))) ≤
      exp (50*(1+∑ i, (d i:ℝ))) := by
  let D := ∑ i, (d i:ℝ)
  have hp : 0 ≤ D := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hcard : Fintype.card (Box d) ≤ 2^(∑ i, d i) := by
    unfold Box
    rw [← prod_pow_eq_pow_sum,Fintype.card_pi]
    apply prod_le_prod'
    intro i _
    rw [Fintype.card_fin]
    exact Nat.lt_two_pow_self
  have he : (2:ℝ)^(∑ i, d i) ≤ exp D := by
    have h₂ : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    refine (pow_le_pow_left₀ (by norm_num) h₂ _).trans_eq ?_
    rw [← exp_nat_mul, mul_one, Nat.cast_sum]
  have hcard' : (Fintype.card (Box d):ℝ) ≤ exp D :=
    le_trans (by exact_mod_cast hcard : _ ≤ (2:ℝ)^(∑ i, d i)) he
  have hb : (boxBound d : ℝ) ≤ exp (4*(1+D)) := by
    rw [boxBound,prod_pow_eq_pow_sum]
    push_cast
    have hu := mul_le_mul hcard' he (by positivity) (exp_pos _).le
    rw [← exp_add] at hu
    have hv := mul_le_mul_of_nonneg_right
      (show 3 ≤ exp 2 by linarith [add_one_le_exp (2:ℝ)]) (exp_pos (D+D)).le
    rw [← exp_add] at hv
    exact le_trans (by linarith [add_one_le_exp (D+D)] : _ ≤ exp (2+(D+D)))
       (exp_le_exp.mpr (by linarith))
  refine ⟨hb,?_⟩
  have ha : amplitude d 0 ≤ exp D := by
    simpa [amplitude,prod_pow_eq_pow_sum] using he
  have hh := mul_le_mul hcard' (mul_le_mul hcard'
    (mul_le_mul (mul_le_mul hb he (by positivity) (exp_pos _).le) ha
      (by unfold amplitude; positivity) (by positivity))
      (by unfold amplitude; positivity) (exp_pos _).le)
      (by unfold amplitude; positivity) (exp_pos _).le
  simp only [←exp_add] at hh
  push_cast
  exact hh.trans (exp_le_exp.mpr (by change _ ≤ 50*(1+D); linarith))

private theorem vanish {c : Box d → ℤ} {g : Fin n → ℝ} {j : Fin n → ℕ}
    (hd : ∀ i, 0 < d i) (hg : ∀ i, g i ∈ Set.Icc 0 1)
    (hj : ∀ i, (j i:ℝ) ≤ ε*d i)
    (hm : ∀ w : Fin n → ℕ, (∑ i, ((w i:ℝ)/d i)*g i) ≤ (∑ i, g i)/2-ε*n →
      ∑ v, c v * ∏ i, (Nat.choose (v i).val (w i):ℤ) = 0)
    (h : Fin n → ℕ)
    (hh : (∑ i, (h i:ℝ)/d i*g i) ≤ (∑ i, g i)/2-2*ε*n) :
    ∑ v, transform c j v * ∏ i, (Nat.choose (v i).val (h i):ℤ) = 0 := by
  by_contra hz
  have hx : (∑ v : Box d, (c v:ℚ) * bin (fun i => (v i).val) j *
      bin (fun i => (v i).val) h) ≠ 0 := by
    have ht : ((∑ v, transform c j v * ∏ i, (Nat.choose (v i).val (h i):ℤ) : ℤ):ℚ) ≠ 0 :=
      by exact_mod_cast hz
    simpa [transform,bin] using ht
  obtain ⟨w,hw,hz'⟩ := reduce_bin hx
  have hw' : (∑ i, ((w i:ℝ)/d i)*g i) ≤ (∑ i, g i)/2-ε*n := by
    calc
      _ ≤ ∑ i, (ε + (h i:ℝ)/d i*g i) := by
        apply sum_le_sum
        intro i _
        have hp : (0:ℝ) < d i := Nat.cast_pos.mpr (hd i)
        refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (show (w i:ℝ) ≤ j i + (h i:ℝ) by exact_mod_cast hw i) hp.le) (hg i).1).trans ?_
        rw [add_div,add_mul]
        apply add_le_add_left
        exact (mul_le_of_le_one_right (by positivity) (hg i).2).trans ((div_le_iff₀ hp).mpr (hj i))
      _ ≤ _ := by rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; linarith
  apply hz'
  have he := congrArg (Int.cast (R:=ℚ)) (hm w hw')
  simpa [bin] using he

private def weight (d : Fin n → ℕ) (L : ℝ) (f : Fin n → ℝ) (i : Fin n) :=
  d i * f i / L

private theorem weight_range {f : Fin n → ℝ} (hl : 0 < L)
    (hm : ∀ i, (2*C+1:ℝ)*(d i*M i:ℝ) ≤ L)
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ (2*C+1:ℝ)*M i) (i) :
    weight d L f i ∈ Set.Icc 0 1 := by
  have hp := (h i).1
  refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) hl.le,(div_le_iff₀ hl).mpr ?_⟩
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_left (h i).2 (Nat.cast_nonneg (d i))).trans
    (by rw [mul_left_comm]; exact hm i)

theorem auxiliary : Auxiliary := by
  intro n r s C ε K he hn hi hr hs d M L p hd hgap hh hl h₁ hm
  let A := weight d L (fun i => (p i).A)
  let B := weight d L (fun i => (p i).B)
  let g := weight d L (fun i => (p i).loss)
  have ha (i) : L*A i = d i * (p i).A := mul_div_cancel₀ _ hl.ne'
  have hb (i) : L*B i = d i * (p i).B := mul_div_cancel₀ _ hl.ne'
  have hg (i) : L*g i = d i * (p i).loss := mul_div_cancel₀ _ hl.ne'
  have H (i) := (p i).bounds hr hs (h₁ i)
  have he' (i) : |((p i).x:ℝ)-1| ≤ exp (-(L*g i/d i)) := by
    rw [hg,mul_div_cancel_left₀ _ (by exact_mod_cast (hd i).ne')]
    exact (p i).error hr hs
  have h₀ (i) : 0 ≤ (p i).loss := le_trans
    (sub_nonneg.mpr (by exact_mod_cast h₁ i)) (H i).2.2.1
  have hA (i) : A i ∈ Set.Icc 0 1 := weight_range hl hm (fun i => (H i).1) i
  have hB (i) : B i ∈ Set.Icc 0 1 := weight_range hl hm (fun i => (H i).2.1) i
  have hG (i) : g i ∈ Set.Icc 0 1 := weight_range hl hm (fun i => ⟨h₀ i,(H i).2.2.2⟩) i
  obtain ⟨c,hc,hc',hw,hm'⟩ := box_exact hd he hn A B g hA hB hG
  obtain ⟨hcB,hE⟩ := sizes d
  have hx (i) : (p i).x ≠ 0 := div_ne_zero
    (by exact_mod_cast (p i).hy.ne') (by exact_mod_cast (p i).hx.ne')
  obtain ⟨j,hj,hj'⟩ := hi d _ c hd hgap hx hh hc (fun v => by
    rw [←Int.cast_abs,←Nat.cast_natAbs]
    exact le_trans (Nat.cast_le.mpr (hc' v)) hcB)
  rw [←transform_value] at hj'
  have ht : transform c j ≠ 0 := by
    intro hz
    rw [hz] at hj'
    simp [valAt] at hj'
  have hw' := fun v (hv : transform c j v ≠ 0) =>
    hw v (fun h => hv (by simp [transform,h]))
  have hu := upper_explicit (ε:=2*ε) (η:=0) hd _ 0 g L _ (transform c j) 0
    hG hl he' (transform_bound hc' j) (by simp) (by simp)
    (by
      intro h hl'
      simpa using vanish hd hG hj (c:=c) (h:=h) (fun w hw => by
        simpa using hm' 0 w (by simpa using hw)) (by simpa using hl'))
  rw [add_zero] at hu
  have hU := hu.trans (mul_le_mul_of_nonneg_right hE (exp_pos _).le)
  have ht' := tie hd hl hr hs p ha hb hg (exp_pos _) ht hw' hj' hU
  rw [log_exp] at ht'
  linarith

#print axioms auxiliary

end Bounds.Roth
