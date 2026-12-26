import Bounds.LadderVariance

/-!
# Elementary mean square estimate for sets of few runs

To count congruent pairs over an interval of moduli, interchange
the modulus with the complementary divisor of the difference. On
each such row use the endpoint bound and a harmonic sum. No
uniformity in the locations or lengths of the individual runs is
needed.
-/

namespace Bounds.Ladder
open Finset

private def Strip (a b k x y : ℕ) : Prop :=
  x+k*a ≤ y ∧ y < x+k*b

private instance (a b k x y : ℕ) : Decidable (Strip a b k x y) := by
  unfold Strip
  infer_instance

private def narrow (a b k x y : ℕ) : ℚ :=
  if Strip a b k x y ∧ y%k = x%k then 1 else 0

private def wide (a b k x y : ℕ) : ℚ :=
  if Strip a b k x y then 1 else 0

private theorem pair_split {a b x y n : ℕ} (ha : 0 < a)
    (hxy : x < y) (hyn : y < n) :
    (∑ p ∈ Ico a b, matching p x y) =
      ∑ k ∈ Ico 1 (n/a+1), narrow a b k x y := by
  let t := y-x
  have ht : 0 < t := by unfold t; omega
  have div (p : ℕ) (_hp : 0 < p) (hd : y%p = x%p) :
      p * (t/p) = t ∧ 0 < t/p ∧ t/(t/p) = p := by
    have he := Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hxy.le).mp hd.symm : p ∣ t)
    have hpos : 0 < t/p := Nat.pos_of_mul_pos_left (ht.trans_eq he.symm)
    refine ⟨he,hpos,?_⟩
    calc t / (t/p) = (p*(t/p)) / (t/p) := congrArg (· / (t/p)) he.symm
         _ = p := Nat.mul_div_cancel _ hpos

  simp only [matching,narrow,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 1
  apply card_bij' (fun p _ => t/p) (fun k _ => t/k)
  · intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hap,hpb⟩ := mem_Ico.mp hp
    obtain ⟨he,hk,_⟩ := div p (ha.trans_le hap) hp'
    have he' : t/p*p = t := by rwa [mul_comm]
    have hl := (Nat.mul_le_mul_left (t/p) hap).trans he'.le
    have hu := he'.symm.trans_lt (Nat.mul_lt_mul_of_pos_left hpb hk)
    have hn : t ≤ n := by unfold t; omega
    have hk' := (Nat.le_div_iff_mul_le ha).mpr (hl.trans hn)
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hk,Nat.lt_succ_of_le hk'⟩,?_,?_⟩
    · unfold Strip
      have : t = y-x := rfl
      omega
    · exact ((Nat.modEq_iff_dvd' hxy.le).mpr (show t/p ∣ t from ⟨p,he'.symm⟩)).symm
  · intro k hk
    obtain ⟨hk,hstrip,hk'⟩ := mem_filter.mp hk
    have hpos : 0 < k := (mem_Ico.mp hk).1
    obtain ⟨he,_,_⟩ := div k hpos hk'
    obtain ⟨hl,hu⟩ := hstrip
    have ht' : t = y-x := rfl
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_of_mul_le_mul_left ?_ hpos,
      Nat.lt_of_mul_lt_mul_left (a:=k) ?_⟩,?_⟩
    · omega
    · omega
    · exact ((Nat.modEq_iff_dvd' hxy.le).mpr
        (show t/k ∣ t from ⟨k,by rw [mul_comm,he]⟩)).symm
  · intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    exact (div p (ha.trans_le (mem_Ico.mp hp).1) hp').2.2
  · intro k hk
    obtain ⟨hk,_,hk'⟩ := mem_filter.mp hk
    exact (div k (mem_Ico.mp hk).1 hk').2.2

private theorem strip_le (U : Finset ℕ) {a b k : ℕ} (ha : 0 < a) (hk : 0 < k) :
    pairs U (narrow a b k) ≤
      (1/(k:ℚ))*pairs U (wide a b k) + (U.card:ℚ)*(ends U).card := by
  unfold narrow wide
  rw [pairs_indicator, pairs_indicator, mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  let A := U.filter (fun y => x < y ∧ Strip a b k x y ∧ y%k = x%k)
  let I := Ico (x+k*a) (x+k*b)
  have h : k*A.card ≤ (U ∩ I).card + k*(ends U).card := by
    refine blocks_runs ?_ (filter_subset _ _) ?_
    · intro y hy z hz
      exact (mem_filter.mp hy).2.2.2.trans (mem_filter.mp hz).2.2.2.symm
    · intro y hy t ht
      obtain ⟨_,_,⟨hl,hu⟩,hr⟩ := mem_filter.mp hy
      have hr' : (x+k*b)%k = x%k := by rw [mul_comm,Nat.add_mul_mod_self_right]
      have hle : y+k ≤ x+k*b := by
        by_contra! h'
        exact hu.not_ge (Nat.ModEq.le_of_lt_add (hr'.trans hr.symm) h')
      exact mem_Ico.mpr ⟨hl.trans (mem_Ico.mp ht).1, (mem_Ico.mp ht).2.trans_le hle⟩
  have hi : (U ∩ I) ⊆ U.filter (fun y => x < y ∧ Strip a b k x y) := by
    intro y hy
    obtain ⟨hy,hi⟩ := mem_inter.mp hy
    refine mem_filter.mpr ⟨hy,?_,mem_Ico.mp hi⟩
    have hl := (mem_Ico.mp hi).1
    have : 0 < k*a := Nat.mul_pos hk (by omega)
    omega
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < k by positivity)
  rw [mul_add,← mul_assoc, mul_one_div_cancel (by positivity),one_mul]
  exact_mod_cast h.trans (Nat.add_le_add_right (card_le_card hi) _)

private theorem weight_le {a b n x y : ℕ} (ha : 0 < a) (hab : a ≤ b) (hxy : x < y) :
    (∑ k ∈ Ico 1 (n/a+1), 1/(k:ℚ) * wide a b k x y) ≤
      harmonic a b + (b:ℚ) * (1/((y-x:ℕ):ℚ)) := by
  rw [mul_one_div]
  refine le_trans ?_ (harmonic_kernel ha hab (Nat.sub_pos_of_lt hxy))
  simp only [wide,mul_ite,mul_one,mul_zero,← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro k hk
  obtain ⟨_,hl,hu⟩ := mem_filter.mp hk
  have hl' : k*a ≤ y-x := by omega
  have hu' : y-x < k*b := by omega
  exact mem_Ico.mpr ⟨(Nat.div_lt_iff_lt_mul (ha.trans_le hab)).mpr hu',
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ha).mpr hl')⟩

private theorem pair_harmonic {U : Finset ℕ} {n : ℕ} (hU : U ⊆ range n) :
    pairs U (fun x y => 1/((y-x:ℕ):ℚ)) ≤ U.card * harmonic 1 (n+1) := by
  unfold pairs
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x _
  rw [← sum_filter]
  have hi : Set.InjOn (fun y => y-x) (↑(U.filter (x < ·)) : Set ℕ) := by
    intro y hy z hz hyz
    have := (mem_filter.mp hy).2
    have := (mem_filter.mp hz).2
    dsimp at hyz
    omega
  rw [← sum_image (g:=fun y : ℕ => y-x) (f:=fun t : ℕ => 1/(t:ℚ)) hi]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro t ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  exact mem_Ico.mpr ⟨Nat.sub_pos_of_lt hy',
    Nat.lt_succ_of_le ((Nat.sub_le y x).trans (mem_range.mp (hU hy)).le)⟩

private theorem match_bound {U : Finset ℕ} {a b n : ℕ}
    (hU : U ⊆ range n) (ha : 0 < a) (hab : a ≤ b) :
    (∑ p ∈ Ico a b, pairs U (matching p)) ≤
      harmonic a b * pairs U (fun _ _ => 1) +
      (b:ℚ)*(U.card * harmonic 1 (n+1)) +
      (↑(n/a):ℚ) * (U.card * (ends U).card) := by
  have hsplit : (∑ p ∈ Ico a b, pairs U (matching p)) =
      ∑ k ∈ Ico 1 (n/a+1), pairs U (narrow a b k) := by
    rw [pairs_sum,pairs_sum]
    exact pairs_congr (fun _ _ _ hy hxy => pair_split ha hxy (mem_range.mp (hU hy)))
  rw [hsplit]
  refine (sum_le_sum (fun k hk => strip_le U (b:=b) ha (mem_Ico.mp hk).1)).trans ?_
  rw [sum_add_distrib,sum_const,Nat.card_Ico,Nat.add_sub_cancel,nsmul_eq_mul]
  apply add_le_add_left
  simp_rw [← pairs_mul]
  rw [pairs_sum]
  have hw := pairs_mono (U:=U) (fun x _ y _ hxy => weight_le (n:=n) ha hab hxy)
  refine hw.trans ?_
  rw [pairs_add, pairs_mul U (b:ℚ)]
  simp only [← pairs_mul,mul_one]
  rw [pairs_mul U (b:ℚ)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (pair_harmonic hU) (by positivity)) _

theorem sieve {U : Finset ℕ} {a b n : ℕ}
    (hU : U ⊆ range n) (ha : 0 < a) (hab : a ≤ b) :
    (∑ p ∈ Ico a b, variance U p) ≤
      (b:ℚ)*U.card + 2*b*(U.card * harmonic 1 (n+1)) +
      2*(↑(n/a):ℚ) * (U.card * (ends U).card) := by
  have hv : (∑ p ∈ Ico a b, variance U p) =
      ((b-a:ℕ):ℚ)*U.card + 2*(∑ p ∈ Ico a b, pairs U (matching p)) -
      (U.card:ℚ)^2 * harmonic a b := by
    unfold harmonic
    rw [mul_sum,mul_sum,← Nat.card_Ico,← nsmul_eq_mul,← sum_const,
      ← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl (fun p hp => by rw [mul_one_div,variance_eq U (ha.trans_le
      (mem_Ico.mp hp).1)])
  rw [hv]
  have hm := match_bound hU ha hab
  have hc := congrArg (fun z => harmonic a b * z) (pairs_const U)
  have hn := mul_nonneg (harmonic_nonneg a b) (show (0:ℚ) ≤ U.card by positivity)
  have hd := mul_le_mul_of_nonneg_right (show ((b-a:ℕ):ℚ) ≤ b by
    exact_mod_cast Nat.sub_le b a) (show (0:ℚ) ≤ U.card by positivity)
  dsimp only at hc
  linarith

end Bounds.Ladder
