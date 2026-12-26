import Bounds.EntropyPadicRank

/-! An elementary zero estimate along a geometric progression, part II.
If all moments at M nodes vanish through order S−1, the isolated
column must be divisible by M distinct linear factors to at least
order S−J. The multiplicity count rules this out. -/

noncomputable section
namespace Bounds.Entropy.Padic
open Finset Polynomial

variable {I J N R k M S m : ℕ} {c z : Fin I × Fin J → ℤ}
  {x : ℚ} {w : Fin J → ℚ}

private def jetPoly (c : Fin I × Fin J → ℤ) (k : ℕ) (w : Fin J → ℚ) (r : ℕ) : ℚ[X] :=
  ∑ u, monomial (exponent k u) ((c u:ℚ)*(exponent k u:ℚ)^r*w u.2)

private lemma jetPoly_shift (a r : ℕ) :
    X^a * jetPoly c k w r =
      ∑ j : Fin J, C (w j) * X^(k*j.val) * column c k j a r := by
  rw [jetPoly,Fintype.sum_prod_type,sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [column,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc (C _),X_pow_mul_monomial,X_pow_mul_monomial,C_mul_monomial]
  simp only [exponent]
  rw [add_right_comm,mul_comm _ (w j)]

private lemma jetPoly_derivative (r : ℕ) :
    jetPoly c k w (r+1) = X * derivative (jetPoly c k w r) := by
  rw [jetPoly,jetPoly,map_sum,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [derivative_monomial,X_mul_monomial]
  by_cases h : exponent k u = 0
  · simp [h]
  · rw [Nat.sub_add_cancel (by omega),pow_succ]
    congr 1
    ring

private lemma jetPoly_zero (hx : x ≠ 0)
    (hw : ∀ u, (z u : ℚ)^m = w u.2*x^exponent k u)
    (h : ∀ s < S, form c (exponent k) z m s = 0) :
    (X - C x)^S ∣ jetPoly c k w 0 := by
  have hd : X^S ∣ taylor x (jetPoly c k w 0) := by
    rw [X_pow_dvd_iff]
    intro s hs
    suffices x^s*(taylor x (jetPoly c k w 0)).coeff s = 0 from
      (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hx)
    rw [taylor_coeff,jetPoly,map_sum,eval_finset_sum,mul_sum]
    have he : (∑ u, (c u:ℚ)*(exponent k u).choose s*(z u:ℚ)^m) = 0 := by
      exact_mod_cast h s hs
    refine Eq.trans (sum_congr rfl ?_) he
    intro u _
    rw [hasseDeriv_monomial,eval_monomial,hw,pow_zero]
    by_cases hsu : s ≤ exponent k u
    · have he : x^s*x^(exponent k u-s) = x^exponent k u := by
        rw [← pow_add,Nat.add_sub_of_le hsu]
      rw [← he]
      ring
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp hsu)]
  obtain ⟨q,hq⟩ := hd
  have h' := congrArg (taylor (-x)) hq
  rw [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_pow,taylor_X,
    map_neg,← sub_eq_add_neg] at h'
  exact ⟨_,h'⟩

private lemma jetPoly_dvd (h : (X-C x)^S ∣ jetPoly c k w 0) (r : ℕ) :
    (X-C x)^(S-r) ∣ jetPoly c k w r := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    obtain ⟨q,hq⟩ := ih
    rw [jetPoly_derivative,hq,derivative_mul,derivative_pow]
    apply dvd_mul_of_dvd_right
    apply dvd_add
    · apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_right
      rw [Nat.sub_sub]
    · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

private lemma combine_dvd (hj : R ≤ J) (h : (X-C x)^S ∣ jetPoly c k w 0)
    (d : Fin N × Fin R → ℚ) :
    (X-C x)^(S-J) ∣ ∑ j : Fin J, C (w j)*X^(k*j.val)*combine c k d j := by
  have he : (∑ j : Fin J, C (w j)*X^(k*j.val)*combine c k d j) =
      ∑ u, C (d u)* (X^u.1.val*jetPoly c k w u.2.val) := by
    simp only [combine,mul_sum,jetPoly_shift,smul_eq_C_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro j _
    rw [mul_left_comm]
  rw [he]
  apply dvd_sum
  intro u _
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    ((pow_dvd_pow _ (show S-J ≤ S-u.2.val by omega)).trans (jetPoly_dvd h _)) _) _

def base (A B : ℤ) (u : Fin I × Fin J) : ℤ :=
  A^(J-u.2.val)*B^u.2.val*3^u.1.val

private lemma node {A B : ℤ} (ha : A ≠ 0) (hb : B ≠ 0)
    (h : ∀ s < S, form c (exponent k) (base A B) m s = 0)
    {j : Fin J} {d : Fin (I*J) × Fin (active c).card → ℚ}
    (hj : combine c k d j ≠ 0) (hother : ∀ l, l ≠ j → combine c k d l = 0) :
    S-J ≤ rootMultiplicity ((3:ℚ)^m) (combine c k d j) := by
  let x := (3:ℚ)^m
  let w (l : Fin J) := (((A:ℚ)^(J-l.val)*B^l.val)^m)/(x^(k*l.val))
  have hx : x ≠ 0 := by unfold x; positivity
  have hw (u : Fin I × Fin J) : ((base A B u:ℤ):ℚ)^m = w u.2*x^exponent k u := by
    unfold base exponent w
    push_cast
    have hq : ((3:ℚ)^u.1.val)^m = x^u.1.val := by
      unfold x
      rw [← pow_mul,← pow_mul,Nat.mul_comm]
    rw [mul_pow,pow_add,hq,mul_comm (x^u.1.val),← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ hx)]
  have hR : (active c).card ≤ J := (card_le_univ _).trans (by rw [Fintype.card_fin])
  have hd := combine_dvd hR (jetPoly_zero hx hw h) d
  rw [sum_eq_single j (fun l _ hl => by rw [hother l hl,mul_zero]) (by simp)] at hd
  let g : ℚ[X] := C (w j)*X^(k*j.val)
  have hg : ¬ g.IsRoot x := by
    rw [IsRoot.def]
    unfold g w
    rw [eval_mul,eval_C,eval_pow,eval_X]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (mul_ne_zero
      (pow_ne_zero _ (by exact_mod_cast ha)) (pow_ne_zero _ (by exact_mod_cast hb))))
      (pow_ne_zero _ hx)) (pow_ne_zero _ hx)
  have hg' : g ≠ 0 := by intro hg'; exact hg (by simp [hg'])
  have hne := mul_ne_zero hg' hj
  have hm := (le_rootMultiplicity_iff hne).mpr hd
  rw [rootMultiplicity_mul hne,rootMultiplicity_eq_zero hg,zero_add] at hm
  exact hm

/-- The rectangle of moments cannot vanish if total multiplicity
after allowing J Euler differentiations reaches I + I*J. -/
theorem zero_estimate {A B : ℤ} (ha : A ≠ 0) (hb : B ≠ 0) (hk : I ≤ k)
    (hc : c ≠ 0) (hsize : I + I*J ≤ M*(S-J))
    (h : ∀ m < M, ∀ s < S, form c (exponent k) (base A B) m s = 0) : False := by
  obtain ⟨j,d,hj,hother⟩ := isolate hk hc
  let t := (range M).image (fun i => (3:ℚ)^i)
  have hd : (S-J) • t.val ≤ (combine c k d j).roots := by
    rw [Multiset.le_iff_count]
    intro x
    rw [Multiset.count_nsmul,count_roots]
    by_cases hx : x ∈ t
    · rw [Multiset.count_eq_one_of_mem t.nodup hx,mul_one]
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
      exact node ha hb (h m (mem_range.mp hm)) hj hother
    · rw [Multiset.count_eq_zero_of_notMem hx,mul_zero]
      exact Nat.zero_le _
  have he := (Multiset.card_le_card hd).trans ((card_roots' _).trans (combine_degree d j k))
  have hi : Function.Injective (fun i : ℕ => (3:ℚ)^i) :=
    (pow_right_strictMono₀ (show (1:ℚ)<3 by norm_num)).injective
  rw [Multiset.card_nsmul,← Finset.card_def,
    show t.card = M by unfold t; rw [card_image_of_injective _ hi,card_range],Nat.mul_comm] at he
  obtain ⟨u,_⟩ := Function.ne_iff.mp hc
  have := u.1.isLt
  omega

end Bounds.Entropy.Padic
