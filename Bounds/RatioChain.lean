import Bounds.RatioSeparation

/-! Propagating small algebraic approximations across a family of adjacent
dyadic denominators. No lower bound for linear forms in logarithms is needed. -/
namespace Bounds.Ratio
open Polynomial Finset

structure Tiny (H d E : ℕ) (x : ℚ) (p : ℤ[X]) : Prop where
  small : Small p H
  irr : Irreducible (rat p)
  pos : 0 < p.natDegree
  deg : p.natDegree ≤ d
  value : (2:ℚ)^E * |eval x (rat p)| < 1

variable {H d E : ℕ} {x : ℚ} {p q : ℤ[X]}

noncomputable def dilate (p : ℤ[X]) (a : ℤ) : ℤ[X] := p.comp (C a * X)

theorem rat_dilate (p : ℤ[X]) (a : ℤ) :
    rat (dilate p a) = (rat p).comp (C (a:ℚ) * X) := by
  simp [rat, dilate, map_comp]

theorem Tiny.expand {a : ℤ} (h : Tiny H d E (a*x) p) (ha : a ≠ 0)
    (ha' : |a| ≤ 4) : Tiny (H+2*d) d E x (dilate p a) := by
  have hd : (dilate p a).natDegree = p.natDegree := by
    rw [dilate, natDegree_comp, natDegree_C_mul_X a ha, mul_one]
  refine ⟨?_, ?_, hd.symm ▸ h.pos, hd.symm ▸ h.deg, ?_⟩
  · intro i
    rw [dilate, comp_C_mul_X_coeff, abs_mul, abs_pow]
    by_cases hi : i ≤ d
    · rw [pow_add, pow_mul, show (2:ℤ)^2 = 4 by norm_num]
      exact mul_le_mul (h.small i)
        ((pow_le_pow_left₀ (abs_nonneg _) ha' i).trans (pow_le_pow_right₀ (by norm_num) hi))
        (by positivity) (by positivity)
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.deg (lt_of_not_ge hi)), abs_zero,
      zero_mul]
    positivity
  · have ha0 : (a:ℚ) ≠ 0 := by exact_mod_cast ha
    letI := invertibleOfNonzero ha0
    rw [rat_dilate, comp_eq_aeval]
    simpa only [algEquivCMulXAddC_apply, map_zero, add_zero] using
      h.irr.map (algEquivCMulXAddC (a:ℚ) 0)
  · simpa only [rat_dilate, eval_comp, eval_mul, eval_C, eval_X] using h.value

private theorem proportional (hp : Tiny H d E x p) (hq : Tiny H d E x q)
    (hx : |x| ≤ 4) (hE : (4*d+H)*(2*d) < E) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ i, (p.coeff i:ℚ) * c = (q.coeff i:ℚ) := by
  have hco := collide hp.pos hp.small hq.small hp.deg hq.deg hx hp.value hq.value hE
  have hd : rat p ∣ rat q := by
    by_contra h
    exact hco (hp.irr.coprime_iff_not_dvd.mpr h)
  obtain ⟨u,hu⟩ := ((hq.irr.dvd_iff.mp hd).resolve_left hp.irr.not_isUnit).symm
  obtain ⟨c,hc,ce⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← ce] at hu
  refine ⟨c,hc.ne_zero,fun i => ?_⟩
  simpa only [coeff_mul_C,coeff_rat] using congrArg (fun f : ℚ[X] => f.coeff i) hu

theorem Tiny.constant (hp : Tiny H d E x p) (hx : 1 ≤ x) : p.coeff 0 ≠ 0 := by
  intro he
  have hxdiv : X ∣ rat p := X_dvd_iff.mpr (by simp [he])
  obtain ⟨u,hu⟩ := ((hp.irr.dvd_iff.mp hxdiv).resolve_left not_isUnit_X).symm
  obtain ⟨c,hc,ce⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← ce] at hu
  have hc' : c = (p.coeff 1:ℚ) := by
    simpa [coeff_mul_C] using congrArg (fun f : ℚ[X] => f.coeff 1) hu
  have hab : 1 ≤ |c| := by
    rw [hc']
    exact_mod_cast Int.one_le_abs (show p.coeff 1 ≠ 0 by
      intro hh
      apply hc.ne_zero
      rw [hc',hh,Int.cast_zero])
  have hv := hp.value
  rw [← hu, eval_mul, eval_X, eval_C, abs_mul] at hv
  exact hv.not_ge (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_mul_of_one_le_of_one_le (hx.trans (le_abs_self _)) hab))


private theorem step {y : ℚ} {a : ℤ} (hp : Tiny H d E x p) (hq : Tiny H d E y q)
    (hx : 1 ≤ x) (hx' : x ≤ 3) (hy : y = a*(x/2)) (ha : a ≠ 0)
    (ha' : |a| ≤ 4) (hE : (4*d+(H+2*d))*(2*d) < E) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ i, (p.coeff i:ℚ) * 2^i * c = (q.coeff i:ℚ) * (a:ℚ)^i := by
  have he : Tiny H d E ((2:ℤ)*(x/2)) p := by
    rw [show ((2:ℤ):ℚ)*(x/2) = x by push_cast; ring]
    exact hp
  rw [hy] at hq
  obtain ⟨c,hc,h⟩ := proportional
    (he.expand (by decide) (by decide)) (hq.expand ha ha')
    (by rw [abs_le]; constructor <;> linarith) hE
  refine ⟨c,hc,fun i => ?_⟩
  have eq := h i
  rw [dilate, dilate, comp_C_mul_X_coeff, comp_C_mul_X_coeff] at eq
  push_cast at eq
  exact eq

/-- Iteration of the comparison. The numerator is an odd integer. -/
private theorem propagate {P : ℚ → ℤ[X] → Prop} {r : ℕ → ℚ} {k : ℕ}
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ 3)
    (hs : ∀ i, ∃ a : ℤ, (a = 1 ∨ a = 3) ∧ r (i+1) = a*(r i/2))
    (hstep : ∀ {x y : ℚ} {a : ℤ} {p q : ℤ[X]}, P x p → P y q →
      1 ≤ x → x ≤ 3 → y = a*(x/2) → a ≠ 0 → |a| ≤ 4 →
      ∃ c : ℚ, c ≠ 0 ∧ ∀ i, (p.coeff i:ℚ) * 2^i * c = (q.coeff i:ℚ) * (a:ℚ)^i)
    (hp : P (r 0) p)
    (hh : ∀ i, i ≤ k → ∃ f, P (r i) f) :
    ∃ (q : ℤ[X]) (A : ℤ) (c : ℚ), P (r k) q ∧ IsCoprime (2:ℤ) A ∧ c ≠ 0 ∧
      ∀ i, (p.coeff i:ℚ) * 2^(k*i) * c = (q.coeff i:ℚ) * (A:ℚ)^i := by
  induction k with
  | zero => exact ⟨p,1,1,hp,isCoprime_one_right,one_ne_zero,by simp⟩
  | succ k ih =>
    obtain ⟨q,A,c,hq,hA,hc,eq⟩ := ih (fun i hi => hh i (by omega))
    obtain ⟨u,hu⟩ := hh _ le_rfl
    obtain ⟨a,ha,ea⟩ := hs k
    obtain ⟨b,hb,eq'⟩ := hstep hq hu (hr k).1 (hr k).2 ea (by omega)
      (by rcases ha with rfl|rfl <;> decide)
    have ha2 : IsCoprime (2:ℤ) a := by
      rcases ha with rfl|rfl
      · exact isCoprime_one_right
      · exact ⟨-1,1,by decide⟩
    refine ⟨u,A*a,c*b,hu,hA.mul_right ha2,mul_ne_zero hc hb,fun i => ?_⟩
    rw [Nat.succ_mul, pow_add, Int.cast_mul, mul_pow]
    calc
      _ = ((p.coeff i:ℚ) * 2^(k*i) * c) * 2^i * b := by ring
      _ = ((q.coeff i:ℚ) * 2^i * b) * (A:ℚ)^i := by rw [eq]; ring
      _ = _ := by rw [eq']; ring

/-- The dyadic growth in the nonconstant coefficient cannot persist for
more than twice the height in bits. -/
theorem avoid_of_step {P : ℚ → ℤ[X] → Prop} {r : ℕ → ℚ} {k : ℕ}
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ 3)
    (hs : ∀ i, ∃ a : ℤ, (a = 1 ∨ a = 3) ∧ r (i+1) = a*(r i/2))
    (hbound : ∀ {x p}, P x p → Tiny H d 0 x p)
    (hstep : ∀ {x y : ℚ} {a : ℤ} {p q : ℤ[X]}, P x p → P y q →
      1 ≤ x → x ≤ 3 → y = a*(x/2) → a ≠ 0 → |a| ≤ 4 →
      ∃ c : ℚ, c ≠ 0 ∧ ∀ i, (p.coeff i:ℚ) * 2^i * c = (q.coeff i:ℚ) * (a:ℚ)^i) (hk : 2*H < k) :
    ∃ i ≤ k, ¬ ∃ p, P (r i) p := by
  by_contra! hh
  obtain ⟨p,hp⟩ := hh _ (Nat.zero_le _)
  obtain ⟨q,A,c,hq,hA,hc,eq⟩ := propagate hr hs hstep hp hh
  have hp := hbound hp
  have hq := hbound hq
  have hc0 : (p.coeff 0:ℚ) * c = q.coeff 0 := by simpa using eq 0
  let j := p.natDegree
  have hj : 0 < j := hp.pos
  have hp0 : p.coeff j ≠ 0 := by
    unfold j
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun he => hp.constant (hr 0).1 (by simp [he]))
  have hq0 : q.coeff j ≠ 0 := by
    intro he
    have f := eq j
    rw [he, Int.cast_zero, zero_mul] at f
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hp0) (by positivity)) hc f
  have he : A^j * (q.coeff j * p.coeff 0) = 2^(k*j) * (p.coeff j * q.coeff 0) := by
    have he' : (A:ℚ)^j * ((q.coeff j:ℚ)*p.coeff 0) =
        2^(k*j) * ((p.coeff j:ℚ)*q.coeff 0) := by
      rw [← hc0]
      linear_combination - (p.coeff 0:ℚ) * eq j
    exact_mod_cast he'
  have hd : (2:ℤ)^(k*j) ∣ q.coeff j * p.coeff 0 :=
    (hA.pow_left.pow_right).dvd_of_dvd_mul_left ⟨_,he⟩
  have hn := mul_ne_zero hq0 (hp.constant (hr 0).1)
  have he' : (2:ℤ)^(k*j) ≤ |q.coeff j * p.coeff 0| :=
    Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr hd)
  rw [abs_mul] at he'
  apply (pow_lt_pow_right₀ (by norm_num : (1:ℤ) < 2)
    (lt_of_lt_of_le hk (Nat.le_mul_of_pos_right k hj))).not_ge
  rw [two_mul, pow_add]
  exact he'.trans (mul_le_mul (hq.small j) (hp.small 0) (by positivity) (by positivity))

theorem avoid {r : ℕ → ℚ} {k : ℕ}
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ 3)
    (hs : ∀ i, ∃ a : ℤ, (a = 1 ∨ a = 3) ∧ r (i+1) = a*(r i/2))
    (hE : (4*d+(H+2*d))*(2*d) < E) (hk : 2*H < k) :
    ∃ i ≤ k, ¬ ∃ p, Tiny H d E (r i) p := by
  refine avoid_of_step (d:=d) hr hs (fun {x p} h => ?_) (fun hp hq hx hx' hy ha ha' =>
    step hp hq hx hx' hy ha ha' hE) hk
  refine ⟨h.small,h.irr,h.pos,h.deg,?_⟩
  apply lt_of_le_of_lt _ h.value
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.zero_le _))
    (abs_nonneg _)

end Bounds.Ratio
