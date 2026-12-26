import Bounds.EntropyPadicRank

/-! An elementary zero estimate along a geometric progression, part II.
If all moments at M nodes vanish through order S−1, the isolated
column must be divisible by M distinct linear factors to at least
order S−J. The multiplicity count rules this out. -/

noncomputable section
namespace Bounds.Entropy.Padic
open Finset Polynomial

variable {I J N R k M S m a b : ℕ} {c z : Fin I × Fin J → ℤ}
  {x : ℚ} {w : Fin J → ℚ} {n : Fin I × Fin J → ℕ}

/-- Affine exponent along the direction (b,a) on the rectangle. -/
def stride (a b : ℕ) (u : Fin I × Fin J) := b*u.1.val + a*u.2.val

private def jetPoly (c : Fin I × Fin J → ℤ) (n : Fin I × Fin J → ℕ)
    (x : ℚ) (w : Fin J → ℚ) (r : ℕ) : ℚ[X] :=
  ∑ u, monomial (n u) ((c u:ℚ)*(n u:ℚ)^r*x^u.1.val*w u.2)

private lemma jetPoly_shift (l r : ℕ) :
    (C x*X^b)^l * jetPoly c (stride a b) x w r =
      ∑ j : Fin J, C (w j) * X^(a*j.val) *
        (column c (stride a b) j l r).comp (C x*X^b) := by
  rw [jetPoly,Fintype.sum_prod_type,sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [column,Polynomial.sum_comp,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [monomial_comp,← C_mul_X_pow_eq_monomial]
  simp only [stride,map_mul,map_pow,pow_add,mul_pow,← pow_mul]
  ring

private lemma jetPoly_derivative (r : ℕ) :
    jetPoly c n x w (r+1) = X * derivative (jetPoly c n x w r) := by
  rw [jetPoly,jetPoly,map_sum,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [derivative_monomial,X_mul_monomial]
  by_cases h : n u = 0
  · simp [h]
  · rw [Nat.sub_add_cancel (by omega),pow_succ]
    congr 1
    ring

private lemma jetPoly_zero (hw : ∀ u, (z u : ℚ)^m = x^u.1.val * w u.2)
    (h : ∀ s < S, form c n z m s = 0) :
    (X - C 1)^S ∣ jetPoly c n x w 0 := by
  have hd : X^S ∣ taylor 1 (jetPoly c n x w 0) := by
    rw [X_pow_dvd_iff]
    intro s hs
    rw [taylor_coeff,jetPoly,map_sum,eval_finset_sum]
    have he : (∑ u, (c u:ℚ)*(n u).choose s*(z u:ℚ)^m) = 0 := by
      exact_mod_cast h s hs
    refine Eq.trans (sum_congr rfl ?_) he
    intro u _
    rw [hasseDeriv_monomial,eval_monomial,hw,pow_zero,one_pow]
    ring
  obtain ⟨q,hq⟩ := hd
  have h' := congrArg (taylor (-1)) hq
  rw [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_pow,taylor_X,
    map_neg,← sub_eq_add_neg] at h'
  exact ⟨_,h'⟩

private lemma jetPoly_dvd (h : (X-C 1)^S ∣ jetPoly c n x w 0) (r : ℕ) :
    (X-C 1)^(S-r) ∣ jetPoly c n x w r := by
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

private lemma combine_dvd (hj : R ≤ J) (h : (X-C 1)^S ∣ jetPoly c (stride a b) x w 0)
    (d : Fin N × Fin R → ℚ) :
    (X-C 1)^(S-J) ∣ ∑ j : Fin J, C (w j)*X^(a*j.val)*
      (combine c (stride a b) d j).comp (C x*X^b) := by
  have he : (∑ j : Fin J, C (w j)*X^(a*j.val)*
      (combine c (stride a b) d j).comp (C x*X^b)) =
      ∑ u, C (d u)* ((C x*X^b)^u.1.val*jetPoly c (stride a b) x w u.2.val) := by
    simp only [combine,Polynomial.sum_comp,mul_sum,jetPoly_shift,smul_eq_C_mul,mul_comp,C_comp]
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

private lemma cancel {f g : ℚ[X]} (hf : ¬f.IsRoot 1)
    (h : (X-C 1)^S ∣ f*g) : (X-C 1)^S ∣ g := by
  by_cases hg : g = 0
  · simp [hg]
  have hf' : f ≠ 0 := by intro hh; exact hf (by simp [hh])
  have hne := mul_ne_zero hf' hg
  have hs := (le_rootMultiplicity_iff hne).mpr h
  rw [rootMultiplicity_mul hne,rootMultiplicity_eq_zero hf,zero_add] at hs
  exact (le_rootMultiplicity_iff hg).mp hs

private lemma pullback {p : ℚ[X]} (hx : x ≠ 0) (hb : 0 < b)
    (h : (X-C 1)^S ∣ p.comp (C x*X^b)) : (X-C x)^S ∣ p := by
  induction S generalizing p with
  | zero => simp
  | succ S ih =>
    have hh : X-C 1 ∣ p.comp (C x*X^b) :=
      (dvd_pow_self _ (by omega : S+1 ≠ 0)).trans h
    rw [dvd_iff_isRoot,IsRoot.def,eval_comp,eval_mul,eval_C,eval_pow,
      eval_X,one_pow,mul_one] at hh
    obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr hh)
    obtain ⟨g,hg⟩ : X-C 1 ∣ C x*X^b-C x := by
      rw [dvd_iff_isRoot,IsRoot.def]
      simp
    have hg' : ¬g.IsRoot 1 := by
      intro h₀
      have hd := congrArg (fun f : ℚ[X] => eval 1 (derivative f)) hg
      rw [IsRoot.def] at h₀
      have : x * (b:ℚ) = 0 := by
        simpa [derivative_mul,derivative_pow,h₀] using hd
      exact (mul_ne_zero hx (by exact_mod_cast hb.ne')) this
    rw [mul_comp,sub_comp,X_comp,C_comp,hg,pow_succ',mul_assoc,
      mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih (cancel hg' h))

private lemma node (hx : x ≠ 0) (hb : 0 < b) (hw : ∀ j, w j ≠ 0)
    (hz : ∀ u, (z u:ℚ)^m = x^u.1.val * w u.2)
    (h : ∀ s < S, form c (stride a b) z m s = 0)
    {j : Fin J} {d : Fin (I*J) × Fin (active c).card → ℚ}
    (hj : combine c (stride a b) d j ≠ 0)
    (hother : ∀ l, l ≠ j → combine c (stride a b) d l = 0) :
    S-J ≤ rootMultiplicity x (combine c (stride a b) d j) := by
  have hR : (active c).card ≤ J := (card_le_univ _).trans (by rw [Fintype.card_fin])
  have hd := combine_dvd hR (jetPoly_zero hz h) d
  rw [sum_eq_single j (fun l _ hl => by rw [hother l hl,zero_comp,mul_zero]) (by simp)] at hd
  have hg : ¬(C (w j)*X^(a*j.val)).IsRoot 1 := by simp [IsRoot.def,hw]
  exact (le_rootMultiplicity_iff hj).mpr (pullback hx hb (cancel hg hd))

/-- Rectangular zero estimate in any positive horizontal direction
and with arbitrary nonzero column weights at each distinct node. -/
theorem weighted_zero (hb : 0 < b)
    (hn : Function.Injective (stride (I:=I) (J:=J) a b))
    (x : ℕ → ℚ) (w : ℕ → Fin J → ℚ)
    (hi : Function.Injective x) (hx : ∀ m, x m ≠ 0) (hw : ∀ m j, w m j ≠ 0)
    (hz : ∀ m u, (z u:ℚ)^m = x m^u.1.val * w m u.2)
    (hc : c ≠ 0) (hsize : I + I*J ≤ M*(S-J))
    (h : ∀ m < M, ∀ s < S, form c (stride a b) z m s = 0) : False := by
  obtain ⟨j,d,hj,hother⟩ := isolate hn hc
  let t := (range M).image x
  have hd : (S-J) • t.val ≤ (combine c (stride a b) d j).roots := by
    rw [Multiset.le_iff_count]
    intro y
    rw [Multiset.count_nsmul,count_roots]
    by_cases hy : y ∈ t
    · rw [Multiset.count_eq_one_of_mem t.nodup hy,mul_one]
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
      exact node (hx m) hb (hw m) (hz m) (h m (mem_range.mp hm)) hj hother
    · rw [Multiset.count_eq_zero_of_notMem hy,mul_zero]
      exact Nat.zero_le _
  have he := (Multiset.card_le_card hd).trans
    ((card_roots' _).trans (combine_degree d j (stride a b)))
  rw [Multiset.card_nsmul,← Finset.card_def,
    show t.card = M by unfold t; rw [card_image_of_injective _ hi,card_range],Nat.mul_comm] at he
  obtain ⟨u,_⟩ := Function.ne_iff.mp hc
  have := u.1.isLt
  omega

def base (A B : ℤ) (u : Fin I × Fin J) : ℤ :=
  A^(J-u.2.val)*B^u.2.val*3^u.1.val

/-- The rectangle of moments cannot vanish if total multiplicity
after allowing J Euler differentiations reaches I + I*J. -/
theorem zero_estimate {A B : ℤ} (ha : A ≠ 0) (hb : B ≠ 0) (hk : I ≤ k)
    (hc : c ≠ 0) (hsize : I + I*J ≤ M*(S-J))
    (h : ∀ m < M, ∀ s < S, form c (exponent k) (base A B) m s = 0) : False := by
  have he : stride (I:=I) (J:=J) k 1 = exponent k := by
    funext u
    simp [stride,exponent]
  rw [← he] at h
  apply weighted_zero (by decide) (he.symm ▸ exponent_inj hk)
    (fun m => 3^m) (fun m j => ((A:ℚ)^(J-j.val)*B^j.val)^m)
    (pow_right_strictMono₀ (by norm_num : (1:ℚ)<3)).injective
    (fun _ => by positivity) _ _ hc hsize h
  · intro m j
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast ha))
      (pow_ne_zero _ (by exact_mod_cast hb)))
  · intro m u
    unfold base
    push_cast
    rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm, mul_comm]

end Bounds.Entropy.Padic
