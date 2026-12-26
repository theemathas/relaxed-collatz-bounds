import Bounds.EntropyClusterResultant

/-! A cluster bound for distinct complex roots of an integer polynomial.
Multiplicity of an auxiliary power does not enter the count. -/

noncomputable section
namespace Bounds.Entropy
open Polynomial Finset
open scoped Classical

private def pairProd (u : Multiset ℂ) (f : ℂ → ℂ → ℝ) :=
  (u.map fun a => (u.map fun b => f a b).prod).prod

private lemma pair_mul (u : Multiset ℂ) (f g : ℂ → ℂ → ℝ) :
    pairProd u f * pairProd u g = pairProd u (fun a b => f a b * g a b) := by
  simp [pairProd, Multiset.prod_map_mul]

private lemma pair_mono (u : Multiset ℂ) (f g : ℂ → ℂ → ℝ)
    (hp : ∀ a b, 0 < f a b) (h : ∀ a b, f a b ≤ g a b) :
    pairProd u f ≤ pairProd u g := by
  apply Multiset.prod_map_le_prod_map₀
  · intro a _
    apply le_of_lt
    apply Multiset.prod_pos
    intro x hx
    obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp hx
    exact hp a b
  · intro a _
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun b _ => (hp a b).le) (fun b _ => h a b)

private def height (a : ℂ) : ℝ := max 1 ‖a‖

private lemma pair_height (u : Multiset ℂ) :
    pairProd u (fun a b => 2 * height a * height b) =
      2^(u.card*u.card) * (u.map height).prod^(2*u.card) := by
  unfold pairProd
  simp only [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    Multiset.prod_map_pow]
  rw [two_mul,pow_add,pow_mul]
  ring

private def premium (s : Finset ℂ) (h : ℕ) (a b : ℂ) : ℝ :=
  if a ∈ s ∧ b ∈ s ∧ a ≠ b then 2^h else 1

private lemma premium_lower (s : Finset ℂ) (h : ℕ) (a b : ℂ) :
    1 ≤ premium s h a b := by
  unfold premium
  split
  · exact one_le_pow₀ (by norm_num)
  · exact le_rfl

private lemma premium_upper {z : ℚ} {s : Finset ℂ} {h : ℕ}
    (hr : ∀ a ∈ s, (2:ℝ)^h * ‖a - (z:ℂ)‖ ≤ 1) (a b : ℂ) :
    premium s h a b * delta a b ≤ 2 * height a * height b := by
  have ha : 1 ≤ height a := le_max_left _ _
  have hb : 1 ≤ height b := le_max_left _ _
  have hab : 1 ≤ height a * height b := one_le_mul_of_one_le_of_one_le ha hb
  have htwo : 2 ≤ 2 * height a * height b := by rw [mul_assoc]; linarith
  by_cases he : a = b
  · simpa [premium, delta, he] using (by linarith only [htwo] : (1:ℝ) ≤ 2 * height a * height b)
  rw [delta, if_neg he]
  unfold premium
  split
  · rename_i H
    apply le_trans _ htwo
    have h0 : ‖a-b‖ ≤ ‖a-(z:ℂ)‖ + ‖b-z‖ := by
      simpa [sub_sub_sub_cancel_right] using norm_sub_le (a-(z:ℂ)) (b-z)
    have h' := mul_le_mul_of_nonneg_left h0 (by positivity : (0:ℝ) ≤ 2^h)
    linarith only [h',hr a H.1,hr b H.2.1]
  · rw [one_mul]
    apply (norm_sub_le a b).trans
    have h₁ : ‖a‖ ≤ height a * height b :=
      (le_max_right _ _).trans (le_mul_of_one_le_right (zero_le_one.trans ha) hb)
    have h₂ : ‖b‖ ≤ height a * height b :=
      (le_max_right _ _).trans (le_mul_of_one_le_left (zero_le_one.trans hb) ha)
    linarith only [h₁,h₂]

private lemma prod_ge_one (u : Multiset ℂ) (f : ℂ → ℝ) (h : ∀ a, 1 ≤ f a) :
    1 ≤ (u.map f).prod := by
  apply Multiset.one_le_prod
  intro x hx
  obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hx
  exact h a

private lemma prod_subset {u v : Multiset ℂ} (hv : u ≤ v)
    (f : ℂ → ℝ) (h : ∀ a, 1 ≤ f a) : (u.map f).prod ≤ (v.map f).prod := by
  obtain ⟨w,rfl⟩ := Multiset.le_iff_exists_add.mp hv
  rw [Multiset.map_add,Multiset.prod_add]
  exact le_mul_of_one_le_right (zero_le_one.trans (prod_ge_one u f h)) (prod_ge_one w f h)

private lemma pair_subset {u v : Multiset ℂ} (hv : u ≤ v)
    (f : ℂ → ℂ → ℝ) (h : ∀ a b, 1 ≤ f a b) : pairProd u f ≤ pairProd v f := by
  have hp (a : ℂ) := prod_ge_one u _ (h a)
  exact (prod_subset hv _ hp).trans <|
    Multiset.prod_map_le_prod_map₀ _ _ (fun a _ => zero_le_one.trans (hp a))
      (fun a _ => prod_subset hv _ (h a))

private lemma premium_value (s : Finset ℂ) (h : ℕ) :
    pairProd s.val (premium s h) = 2^(h*s.card*(s.card-1)) := by
  change (∏ a ∈ s, ∏ b ∈ s, premium s h a b) = _
  have ht (a : ℂ) (ha : a ∈ s) : (∏ b ∈ s, premium s h a b) = ((2:ℝ)^h)^(s.card-1) := by
    rw [← prod_erase_mul _ _ ha, show premium s h a a = 1 by simp [premium], mul_one]
    rw [← card_erase_of_mem ha, ← prod_const]
    exact prod_congr rfl fun b hb => if_pos ⟨ha,(mem_erase.mp hb).2,(mem_erase.mp hb).1.symm⟩
  rw [prod_congr rfl ht,prod_const, ← pow_mul, ← pow_mul]
  congr 1
  ring

private lemma cluster_value {f : ℂ[X]} {z : ℚ} {s : Finset ℂ} {h : ℕ}
    (hs : s.val ≤ f.roots) (hr : ∀ a ∈ s, (2:ℝ)^h * ‖a - (z:ℂ)‖ ≤ 1)
    (hl : 1 ≤ ‖f.leadingCoeff‖^(2*f.natDegree) * arcProd f.roots) :
    (2:ℝ)^(h*s.card*(s.card-1)) ≤
      2^(f.natDegree*f.natDegree) * f.mahlerMeasure^(2*f.natDegree) := by
  have hc := (IsAlgClosed.splits f).natDegree_eq_card_roots
  have h₁ := pair_subset hs _ (premium_lower s h)
  have h₂ := pair_mono f.roots (fun a b => premium s h a b * delta a b)
    (fun a b => 2 * height a * height b)
    (fun a b => mul_pos (zero_lt_one.trans_le (premium_lower s h _ _)) (delta_pos a b))
    (premium_upper hr)
  rw [← pair_mul,pair_height, ← hc] at h₂
  rw [← premium_value]
  apply h₁.trans
  calc
    _ ≤ pairProd f.roots (premium s h) *
          (‖f.leadingCoeff‖^(2*f.natDegree) * arcProd f.roots) :=
      le_mul_of_one_le_right (zero_le_one.trans ((show 1 ≤ pairProd s.val (premium s h) by
        rw [premium_value]
        exact one_le_pow₀ (by norm_num)).trans h₁)) hl
    _ = _ := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by
      rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, mul_pow]
      unfold height
      ring

/-- Distinct roots lying in one small disk cost height. A translated
resultant automatically omits equal-root pairs. -/
theorem cluster {B : ℤ[X]} {m G h : ℕ} {z : ℚ} {s : Finset ℂ}
    (hb : B ≠ 0) (hm : B.natDegree ≤ m) (hg : ∀ i, |B.coeff i| ≤ 2^G)
    (hs : ∀ a ∈ s, Polynomial.eval a (B.map (Int.castRingHom ℂ)) = 0)
    (hr : ∀ a ∈ s, (2:ℝ)^h * ‖a - (z:ℂ)‖ ≤ 1) :
    h * s.card * (s.card-1) ≤ 10*m*(G+m) := by
  let f := B.map (Int.castRingHom ℂ)
  have hf : f ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).mpr hb
  have hs' : s.val ≤ f.roots := (Multiset.le_iff_subset s.nodup).mpr
    fun a ha => (Polynomial.mem_roots hf).mpr (hs _ ha)
  have he := cluster_value hs' hr (resultant_lower hb)
  have hμ : f.mahlerMeasure ≤ 2^(m+1+G) := Ratio.measure (Nat.lt_succ_of_le hm) hg
  have hd : f.natDegree ≤ m := natDegree_map_le.trans hm
  have he' : h*s.card*(s.card-1) ≤ f.natDegree*f.natDegree+(m+1+G)*(2*f.natDegree) := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    rw [pow_add,pow_mul (2:ℝ) (m+1+G)]
    exact he.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mahlerMeasure_nonneg _) hμ _) (by positivity))
  refine he'.trans ?_
  apply (Nat.add_le_add (Nat.mul_le_mul hd hd) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hd))).trans
  have hh : m ≤ m*m := by
    by_cases hp : m = 0
    · simp [hp]
    · exact Nat.le_mul_of_pos_left m (by omega)
  linarith only [hh,Nat.zero_le (m*G),Nat.zero_le (m*m)]

/-- An arbitrary power of a fixed factor has no extra cost in the
number of distinct small roots of a translate. -/
theorem cluster_pow {A B : ℤ[X]} {m G h k t : ℕ} {z : ℚ} {s : Finset ℂ}
    (ha : A ≠ 0) (hb : B ≠ 0) (hm : B.natDegree ≤ m) (hg : ∀ i, |B.coeff i| ≤ 2^G)
    (hs : ∀ a ∈ s, Polynomial.eval a
      (Polynomial.taylor (z:ℂ) ((A^k * B).map (Int.castRingHom ℂ))) = 0)
    (hr : ∀ a ∈ s, (2:ℝ)^h * ‖a‖ ≤ 1) (ht : 10*m*(G+m) < h*t*t) :
    s.card ≤ A.natDegree + t := by
  let f := A.map (Int.castRingHom ℂ)
  let P (a : ℂ) := Polynomial.eval (a+z) f = 0
  have hf : f ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).mpr ha
  have hc : (s.filter P).card ≤ A.natDegree := by
    have hl : ((s.filter P).image (fun a : ℂ => a+z)).val ≤ f.roots := by
      apply (Multiset.le_iff_subset (Finset.nodup _)).mpr
      intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact (Polynomial.mem_roots hf).mpr (mem_filter.mp hb).2
    have h := Multiset.card_le_card hl
    rw [← Finset.card_def,card_image_of_injective _ (fun _ _ => add_right_cancel)] at h
    exact h.trans ((Polynomial.card_roots' f).trans natDegree_map_le)
  let T := {a ∈ s | ¬P a}
  have hh : T.card ≤ t := by
    let U := T.image (fun a : ℂ => a+z)
    have hu (b : ℂ) (h : b ∈ U) :
        Polynomial.eval b (B.map (Int.castRingHom ℂ)) = 0 := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨ha,hne⟩ := mem_filter.mp ha
      have h' := hs a ha
      rw [taylor_eval,Polynomial.map_mul,Polynomial.map_pow,eval_mul,eval_pow] at h'
      exact (mul_eq_zero.mp h').resolve_left (pow_ne_zero _ hne)
    have hr' (b : ℂ) (hb : b ∈ U) : (2:ℝ)^h * ‖b - (z:ℂ)‖ ≤ 1 := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      rw [add_sub_cancel_right]
      exact hr _ (mem_filter.mp ha).1
    have hl := cluster hb hm hg hu hr'
    have he : U.card = T.card := card_image_of_injective _ (fun _ _ => add_right_cancel)
    rw [he] at hl
    by_contra! h
    exact (hl.trans_lt ht).not_ge (Nat.mul_le_mul (Nat.mul_le_mul_left _ h.le) (by omega))
  have he : (s.filter P).card + T.card = s.card := card_filter_add_card_filter_not _
  omega

end Bounds.Entropy
