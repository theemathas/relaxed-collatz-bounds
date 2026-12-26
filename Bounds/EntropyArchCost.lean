import Bounds.EntropyArchJets
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Equally or more widely spaced nodes incur at most an exponential
cost, rather than a factorial cost, in confluent interpolation. -/

noncomputable section
namespace Bounds.Entropy.Arch
open Finset Real Polynomial

variable {x : ℕ → ℝ} {i j M S : ℕ}

structure Spaced (x : ℕ → ℝ) (M : ℕ) : Prop where
  bounds : ∀ i < M, 0 ≤ x i ∧ x i ≤ 1/16
  gap : ∀ i j, i < j → j < M → (j:ℝ) - i ≤ 64*M*(x j - x i)

private lemma partial_cost (n M : ℕ) (hn : n ≤ M) :
    (∏ j ∈ range n, 128 * (M:ℝ) / (j+1:ℝ)) ≤ 2^(9*M) := by
  rw [prod_div_distrib,prod_const,card_range,
    show (∏ j ∈ range n, (j+1:ℝ)) = (n.factorial:ℝ) by
      rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
      simp]
  · rw [mul_pow,mul_div_assoc]
    have he : exp (M:ℝ) ≤ 4^M := by
      rw [← mul_one (M:ℝ),Real.exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_three]) _
    refine (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤128) hn)
      ((Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) _).trans he)
      (by positivity) (by positivity)).trans ?_
    rw [← mul_pow,pow_mul]
    norm_num


lemma Spaced.separated (h : Spaced x M) (hi : i < j) (hj : j < M) :
    x i < x j := by
  have h₀ : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hk : (0:ℝ) < (j:ℝ)-i := sub_pos.mpr (Nat.cast_lt.mpr hi)
  exact sub_pos.mp (pos_of_mul_pos_right (hk.trans_le (h.gap i j hi hj))
    (by positivity : (0:ℝ) ≤ 64*M))

lemma Spaced.inj (h : Spaced x M) : Set.InjOn x ↑(range M) := by
  intro i hi j hj heq
  rcases lt_trichotomy i j with hlt | he | hlt
  · exact (h.separated hlt (mem_range.mp hj)).ne heq |>.elim
  · exact he
  · exact (h.separated hlt (mem_range.mp hi)).ne heq.symm |>.elim

lemma Spaced.close (h : Spaced x M) (hi : i < M) (hj : j < M) : |x i - x j| ≤ 1/16 := by
  obtain ⟨ha,hb⟩ := h.bounds i hi
  obtain ⟨hc,hd⟩ := h.bounds j hj
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private lemma upper_weight (h : Spaced x M) (hi : i < j) (hj : j < M) :
    weight (128*M) (x i) (x j) ≤ 128*M / ((j:ℝ)-i) := by
  have ht := h.separated hi hj
  rw [weight,if_neg ht.ne,abs_of_neg (sub_neg.mpr ht)]
  apply (div_le_div_iff₀ (by linarith) (sub_pos.mpr (Nat.cast_lt.mpr hi))).mpr
  linarith only [h.gap i j hi hj]

private lemma weight_symm (a b c : ℝ) : weight c a b = weight c b a := by
  simp [weight,abs_sub_comm a b,eq_comm]


private lemma weight_ge (h : Spaced x M) (hi : i < M) (hj : j < M) :
    1 ≤ weight (128*M) (x i) (x j) := by
  unfold weight
  split
  · linarith only [show (1:ℝ) ≤ M by exact_mod_cast (show 1 ≤ M by omega)]
  · next hne =>
      exact (one_le_div (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr
        ((h.close hi hj).trans (by norm_num))

private lemma weight_le (h : Spaced x M) (hi : i < M) (hj : j < M) :
    weight (128*M) (x i) (x j) ≤ 128*M := by
  wlog hk : i ≤ j generalizing i j
  · rw [weight_symm]
    exact this hj hi (le_of_not_ge hk)
  rcases hk.eq_or_lt with rfl|hh
  · simp [weight]
  exact (upper_weight h hh hj).trans (div_le_self (by positivity)
    (by linarith only [show (i:ℝ) + 1 ≤ j by exact_mod_cast hh]))

private lemma row_cost (h : Spaced x M) (hi : i < M) :
    (∏ j ∈ range M, weight (128*M) (x i) (x j)) ≤ (2:ℝ)^(26*M) := by
  have h₀ : (∏ j ∈ range i, weight (128*M) (x i) (x j)) ≤ (2:ℝ)^(9*M) := by
    rw [← prod_range_reflect]
    refine le_trans (prod_le_prod ?_ ?_) (partial_cost i M hi.le)
    · intro j _
      exact zero_le_one.trans (weight_ge h hi (by omega))
    · intro j hj
      have hj' := mem_range.mp hj
      have he : (i:ℝ) - (↑(i-1-j:ℕ):ℝ) = j+1 := by
        rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
        ring
      rw [weight_symm,← he]
      exact upper_weight h (by omega) hi
  have h₁ : (∏ j ∈ range (M-(i+1)), weight (128*M) (x i) (x (i+1+j))) ≤
      (2:ℝ)^(9*M) := by
    refine le_trans (prod_le_prod ?_ ?_) (partial_cost _ M (Nat.sub_le _ _))
    · intro j hj
      have hj' := mem_range.mp hj
      exact zero_le_one.trans (weight_ge h hi (by omega))
    · intro j hj
      have hj' := mem_range.mp hj
      have he : (↑(i+1+j:ℕ):ℝ) - i = j+1 := by push_cast; ring
      rw [← he]
      exact upper_weight h (by omega) (by omega)
  have hm : 128*(M:ℝ) ≤ 2^(8*M) := by
    have hM : (M:ℝ) ≤ 2^M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
    refine (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ)≤128)).trans ?_
    rw [show (128:ℝ) = 2^7 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hp := prod_range_add (fun j => weight (128*M) (x i) (x j)) (i+1) (M-(i+1))
  rw [Nat.add_sub_of_le hi,prod_range_succ] at hp
  rw [hp,show weight (128*M) (x i) (x i) = 128*M by simp [weight]]
  rw [show 26*M=9*M+8*M+9*M by omega,pow_add,pow_add]
  refine mul_le_mul (mul_le_mul h₀ hm (by positivity) (by positivity)) h₁
    (prod_nonneg ?_) (by positivity)
  intro j hj
  have hj' := mem_range.mp hj
  exact zero_le_one.trans (weight_ge h hi (by omega))


theorem Spaced.row (h : Spaced x M) (S : ℕ) {z : ℝ} (hz : z ∈ (range M).image x) :
    cost (128*M) (S • ((range M).image x).val) z ≤ 2^(26*M*S) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  rw [cost,Multiset.map_nsmul,Multiset.prod_nsmul,pow_mul]
  change (∏ z ∈ (range M).image x, weight (128*M) (x i) z)^S ≤ _
  rw [prod_image h.inj]
  apply pow_le_pow_left₀ _ (row_cost h (mem_range.mp hi))
  exact prod_nonneg (fun j hj => zero_le_one.trans
    (weight_ge h (mem_range.mp hi) (mem_range.mp hj)))

/-- Extrapolate the S-th coefficient from all preceding coefficients at M
nodes, spaced at least 1/(64 M) apart within the interval [0, 1/16]. -/
theorem Spaced.extrapolate (h : Spaced x M) {A : ℝ} {P : ℝ[X]}
    (hi : i < M) (ha : 0 ≤ A) (hb : ∀ j, |(taylor (x i) P).coeff j| ≤ A)
    (hs : ∀ m < M, ∀ j < S, |(taylor (x m) P).coeff j| * 2^(28*M*S) ≤ 1) :
    |(taylor (x i) P).coeff S| * 2^(2*M*S) ≤ 16^S * (2+A) := by
  let t := (range M).image x
  let a := S • t.val
  let c := 128*(M:ℝ)
  have hc : 1 ≤ c := by
    unfold c
    linarith only [show (1:ℝ) ≤ M by exact_mod_cast (show 1 ≤ M by omega)]
  have hmem {z : ℝ} (hz : z ∈ a) : ∃ j < M, x j = z := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (show z ∈ t from Multiset.mem_of_mem_nsmul hz)
    exact ⟨j,mem_range.mp hj,rfl⟩
  have hcard : a.card = M*S := by
    rw [show a = S • t.val from rfl, Multiset.card_nsmul, ← Finset.card_def,
      show t.card = M by unfold t; rw [card_image_of_injOn h.inj,card_range], Nat.mul_comm]
  have hsmall (z : ℝ) (hz : z ∈ a) (y : ℝ) (hy : y ∈ a) :
      1 ≤ weight c z y ∧ weight c z y ≤ c := by
    obtain ⟨j,hj,rfl⟩ := hmem hz
    obtain ⟨k,hk,rfl⟩ := hmem hy
    exact ⟨weight_ge h hj hk,weight_le h hj hk⟩
  have hclose (z : ℝ) (hz : z ∈ a) : |x i - z| ≤ 1/16 := by
    obtain ⟨j,hj,rfl⟩ := hmem hz
    exact h.close hi hj
  let ε := (1/4:ℝ)^(M*S)
  have he : 0 ≤ ε := by unfold ε; positivity
  have heq : ε = 1 / (2:ℝ)^(2*M*S) := by
    unfold ε
    rw [div_pow,one_pow,Nat.mul_assoc,pow_mul (2:ℝ) 2]
    norm_num
  have hp : ∀ z ∈ a, ∀ j < a.count z,
      |(taylor z P).coeff j| * cost c a z ≤ ε * c^j := by
    intro z hz j hj
    have hzs := Multiset.mem_of_mem_nsmul hz
    rw [show a = S • t.val from rfl,Multiset.count_nsmul,
      Multiset.count_eq_one_of_mem t.nodup hzs,mul_one] at hj
    have hw : cost c a z ≤ 2^(26*M*S) := h.row S hzs
    obtain ⟨m,hm,rfl⟩ := hmem hz
    refine (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans
      (le_trans ?_ (le_mul_of_one_le_right he (one_le_pow₀ hc)))
    rw [heq,le_div_iff₀ (by positivity),mul_assoc,← pow_add,
      show 26*M*S+2*M*S=28*M*S by ring]
    exact hs m hm j hj
  have hh := interpolate a ha he hc hsmall hclose hb hp S
  rw [hcard,show (1/4:ℝ)^(M*S) = ε by rfl,← add_mul,← mul_assoc,
    heq,← mul_div_assoc,mul_one] at hh
  exact (le_div_iff₀ (by positivity)).mp hh

end Bounds.Entropy.Arch
