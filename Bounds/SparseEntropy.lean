import Bounds.LadderSample

/-! Arbitrarily high-density geometric samples for the entropy argument.
The scale of T is fixed in advance, independently of the stride.
The counting and divisibility calculations extend LadderSelect and
LadderSample, retaining the exact local ratios on uninterrupted runs. -/

namespace Bounds.Entropy
open Finset RelaxedCollatz Ladder

open scoped Classical in
private theorem bad_card {J G : ℕ} (j : Fin J → ℕ) (u X : ℕ) :
    #{b ∈ range X | ¬Separated G j (b+u)} ≤ J*(2*G+1) := by
  let I (i : Fin J) := Icc (j i-u-G) (j i+G-u)
  have hsub : {b ∈ range X | ¬Separated G j (b+u)} ⊆ univ.biUnion I := by
    intro b hb
    have h := (mem_filter.mp hb).2
    unfold Separated at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    obtain ⟨h₁,h₂⟩ := not_or.mp hi
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ i, (I i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin J, (2*G+1) := by
      refine sum_le_sum (fun i _ => ?_)
      unfold I
      rw [Nat.card_Icc]
      omega
    _ = _ := by simp

open scoped Classical in
theorem select_dense {J G M : ℕ} (j : Fin J → ℕ) (v s : ℕ) :
    ∃ b ≤ s*(J*(2*G+1)), ∃ U ⊆ range M,
      s*(M-U.card) ≤ M ∧ ∀ i ∈ U, Separated G j (b+v*i) := by
  let X := s*(J*(2*G+1))+1
  let S (b : ℕ) := {i ∈ range M | ¬Separated G j (b+v*i)}
  have hm : (∑ b ∈ range X, (S b).card) =
      ∑ i ∈ range M, #{b ∈ range X | ¬Separated G j (b+v*i)} := by
    unfold S
    have hf (p : ℕ → Prop) [DecidablePred p] (s : Finset ℕ) :
        #{i ∈ s | p i} = ∑ i ∈ s, if p i then (1:ℕ) else 0 := by
      simpa only [Nat.cast_id] using (sum_boole (R:=ℕ) p s).symm
    simp_rw [hf]
    rw [sum_comm]
  have ht := sum_le_sum (s:=range M) (fun i _ => bad_card (G:=G) j (v*i) X)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id,← hm] at ht
  have ex : ∃ b < X, s*(S b).card ≤ M := by
    by_contra! h
    have hsum : (∑ _b ∈ range X, M) < ∑ b ∈ range X, s*(S b).card :=
      sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by unfold X;omega))
        (fun b hb => h b (mem_range.mp hb))
    rw [← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at hsum
    have h₁ := hsum.trans_le (Nat.mul_le_mul_left _ ht)
    rw [mul_left_comm, Nat.mul_comm X] at h₁
    exact h₁.not_ge (Nat.mul_le_mul_left _ (by unfold X; omega))
  obtain ⟨b,hb,hs⟩ := ex
  refine ⟨b,Nat.le_of_lt_succ hb,{i ∈ range M | Separated G j (b+v*i)},filter_subset _ _,
    ?_,fun i hi => (mem_filter.mp hi).2⟩
  have hh := card_filter_add_card_filter_not (s := range M)
    (fun i => Separated G j (b+v*i))
  rw [card_range] at hh
  unfold S at hs
  exact (Nat.mul_le_mul_left _ (by omega)).trans hs

private theorem early_bound {J K R : ℕ} {c : Fin J → ℤ} {i j : Fin J → ℕ}
    (hJ : J ≤ 2^R) (hK : K ≤ 2^R)
    (ht : ∀ u, (c u).natAbs ≤ K ∧ ratio (i u) (j u) ≤ K) (G b : ℕ) :
    |early c i j G b| ≤ 2^(3*R) := by
  unfold early
  rw [show 3*R = R+(R+R) by omega]
  apply exp_sum
  · exact (card_filter_le _ _).trans (by simpa using hJ)
  intro u _
  apply exp_mul
  · have h : |c u| ≤ (2:ℤ)^R := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast (ht u).1.trans hK
    exact_mod_cast h
  · rw [abs_of_pos (RelaxedCollatz.ratio_pos _ _)]
    exact (ht u).2.trans (by exact_mod_cast hK)

private def scaleAt (q b : ℕ) : ℚ := 3^q / 2^b

private theorem scale_pos (q b : ℕ) : 0 < scaleAt q b := by
  unfold scaleAt
  positivity

private theorem anchor (b : ℕ) :
    ∃ q, 1 ≤ scaleAt q b ∧ scaleAt q b ≤ 3 := by
  let q := Nat.clog 3 (2^b)
  refine ⟨q, ?_, ?_⟩
  · rw [scaleAt,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 3) (2^b)
  rw [scaleAt,div_le_iff₀ (by positivity)]
  suffices h : (3:ℕ)^q ≤ 3*2^b by exact_mod_cast h
  by_cases hp : 1 < (2:ℕ)^b
  · have hq : 0 < q := Nat.clog_pos (by decide) hp
    have hu : (3:ℕ)^(q-1) < 2^b := Nat.pow_pred_clog_lt_self (by decide) hp
    rw [show q=q-1+1 by omega,pow_succ']
    omega
  · have hq : q = 0 := Nat.clog_of_right_le_one (by omega) _
    rw [hq,pow_zero]
    have : 0 < (2:ℕ)^b := by positivity
    omega

variable {A r : ℚ} {G M J K L x y a B D s i b v q t H : ℕ}

private theorem normalize (hG : 0 < G) (hL : 500*G ≤ L)
    (h₁ : 1 ≤ A) (h₂ : A ≤ 3) (hD : 0 < D) (hD' : D ≤ 2^G)
    (hx : 2^L ≤ x) (hx' : x ≤ 2^(L+1)) :
    ∃ H : ℕ, 300*G ≤ H ∧ H ≤ 305*G ∧
      2^(L-300*G) ≤ A*(D*x)/2^H ∧ A*(D*x)/2^H ≤ 2^(L-300*G+1) := by
  let R : ℚ := A*(D*x)
  let n := L-300*G
  have lo : (2:ℚ)^(n+300*G) ≤ R := by
    rw [show n+300*G=L by unfold n; omega]
    exact (show (2:ℚ)^L ≤ x by exact_mod_cast hx).trans
      ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1≤D from hD))).trans
        (le_mul_of_one_le_left (by positivity) h₁))
  have hi : R ≤ 2^(n+305*G) := by
    calc
      _ ≤ 2^2*(2^G*2^(L+1)) := mul_le_mul (h₂.trans (by norm_num))
        (mul_le_mul (by exact_mod_cast hD') (by exact_mod_cast hx') (by positivity) (by positivity))
        (by positivity) (by positivity)
      _ = (2:ℚ)^(2+(G+(L+1))) := by simp only [pow_add]
      _ ≤ _ := exp_mono (by unfold n; omega)
  have ex : ∃ k : ℕ, 300*G ≤ k ∧ R ≤ 2^(n+1+k) :=
    ⟨305*G,by omega,hi.trans (exp_mono (by omega))⟩
  let k := Nat.find ex
  obtain ⟨hk,hk'⟩ := Nat.find_spec ex
  have ht : k ≤ 305*G := Nat.find_min' ex ⟨by omega,hi.trans (exp_mono (by omega))⟩
  refine ⟨k,hk,ht,(le_div_iff₀ (by positivity)).mpr ?_,(div_le_iff₀ (by positivity)).mpr ?_⟩
  · rw [←pow_add]
    change (2:ℚ)^(n+k) ≤ R
    by_cases he : k = 300*G
    · rwa [he]
    have hh := Nat.find_min ex (show k-1 < k by unfold k at *; omega)
    exact le_of_not_ge (fun t => hh ⟨by unfold k at *; omega,by
      rw [show n+1+(k-1) = n+k by unfold k at *; omega]; exact t⟩)
  · rw [←pow_add]
    exact hk'

private theorem den_bound (hK : K ≤ 2^G)
    (he : i+2500*G ≤ b) {u : ℕ} (ht : 1 ≤ K * ratio u i)
    (hq : 1 ≤ scaleAt q b) : u ≤ q := by
  have hm : (3:ℚ)^u ≤ K*2^i := by
    rw [ratio, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul] at ht
    exact ht
  have hb : (2:ℚ)^b ≤ 3^q := (one_le_div (by positivity)).mp hq
  apply (pow_le_pow_iff_right₀ (show (1:ℚ)<3 by norm_num)).mp
  calc
    _ ≤ (K:ℚ)*2^i := hm
    _ ≤ (2:ℚ)^G*2^i := mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by positivity)
    _ = (2:ℚ)^(G+i) := by rw [pow_add]
    _ ≤ (2:ℚ)^b := exp_mono (by omega)
    _ ≤ _ := hb

private theorem travel (hM : M ≤ G) (hi : i < M) (h₁ : 1 ≤ A) (h₂ : A ≤ 3)
    (hr : 1 ≤ r) (hr' : r ≤ 3) : 1 ≤ A*r^i ∧ A*r^i ≤ 2^(2*G) := by
  refine ⟨one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ hr),?_⟩
  calc
    _ ≤ 3 * 3^i := mul_le_mul h₂ (pow_le_pow_left₀ (by linarith) hr' _)
      (pow_nonneg (by linarith) _) (by norm_num)
    _ = 3^(i+1) := (pow_succ' ..).symm
    _ ≤ (2^2)^(i+1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ _ := by rw [← pow_mul]; exact exp_mono (by omega)

private theorem sample_room (hG : 0 < G) (hs : 0 < s)
    (hb : b ≤ s*(J*(2*(2500*G)+1))) (hv : v ≤ 2000*G) (hi : i < M)
    (hB : 10000*(J+1)*s*G+2000*M*G ≤ B) :
    b+v*i+2500*G ≤ B := by
  have h₁ : b ≤ 5001*J*s*G := by
    apply hb.trans
    rw [show 5001*J*s*G = s*(J*(5001*G)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h₂ : v*i ≤ 2000*M*G := by
    rw [show 2000*M*G = 2000*G*M by ring]
    exact Nat.mul_le_mul hv hi.le
  have h₃ : G ≤ s*G := Nat.le_mul_of_pos_left _ hs
  rw [show 10000*(J+1)*s*G = 10000*(J*s*G)+10000*(s*G) by ring] at hB
  rw [show 5001*J*s*G = 5001*(J*s*G) by ring] at h₁
  omega

private theorem integer_sample {c : Fin J → ℤ} {u j : Fin J → ℕ}
    (hK : K ≤ 2^G)
    (ht : ∀ z, (c z).natAbs ≤ K ∧ u z ≤ K*(L+1) ∧ j z ≤ K*(L+1) ∧
      1 ≤ K * ratio (u z) (j z) ∧ ratio (u z) (j z) ≤ K)
    (he : (D:ℚ)*x + ∑ z, (c z:ℚ)*ratio (u z) (j z) = D * ratio a B * y)
    (hB : b+2500*G ≤ B) (hz : Separated (2500*G) j b)
    (hH : H ≤ 305*G) (hq : 1 ≤ scaleAt q b) :
    ∃ w : ℤ, scaleAt q b * (D*x + early c u j (2500*G) b) / 2^H = w := by
  have hu : ∀ z, j z + 2500*G ≤ b → u z ≤ q :=
    fun z h => den_bound hK h (ht z).2.2.2.1 hq
  obtain ⟨w,h⟩ := divisible he (fun z => (ht z).2.1) hB hz hu
  refine ⟨2^(2500*G-H)*w,?_⟩
  unfold scaleAt
  rw [h]
  push_cast
  rw [div_eq_iff (by positivity),mul_right_comm _ (w:ℚ) (2^H),← pow_add,
    Nat.sub_add_cancel (by omega : H ≤ 2500*G)]

private theorem error_estimate {C Z : ℚ}
    (hA : 1 ≤ A) (hA' : A ≤ 2^(2*G)) (hC : |C| ≤ 2^(3*G))
    (hH : 300*G ≤ H) :
    |A * (Z+C) / 2^H - A*Z/2^H| * 2^(100*G) ≤ 1 := by
  rw [←sub_div,mul_add,add_sub_cancel_left,abs_div,abs_of_pos (by positivity : (0:ℚ)<2^H),
    div_mul_eq_mul_div,div_le_one (by positivity)]
  have ha : |A| ≤ 2^(2*G) := by rwa [abs_of_pos (by linarith : 0<A)]
  calc
    _ ≤ 2^(2*G+3*G) * (2:ℚ)^(100*G) :=
      mul_le_mul_of_nonneg_right (exp_mul ha hC) (by positivity)
    _ ≤ _ := by rw [←pow_add]; exact exp_mono (by omega)

private theorem same_early {j : Fin J → ℕ} (c : Fin J → ℤ) (u : Fin J → ℕ)
    (hv : v ≤ 2000*G) (h : Separated (2500*G) j b) :
    early c u j (2500*G) (b+v) = early c u j (2500*G) b := by
  unfold early
  apply sum_congr _ (fun _ _ => rfl)
  ext z
  have := h z
  simp only [mem_filter,mem_univ,true_and]
  omega

/-- The dense sample has a prescribed binary scale, exponentially
small errors, and exact geometric ratios on its uninterrupted runs. -/
theorem sampled (hG : 0 < G) (hs : 0 < s) (hM : M ≤ G)
    (hL : 500*G ≤ L) (hJ : J ≤ 2^G) (hK : K ≤ 2^G)
    (hv : v ≤ 2000*G) (hstep : r = 3^t / 2^v) (hr : 1 ≤ r) (hr' : r ≤ 3)
    (hB : 10000*(J+1)*s*G+2000*M*G ≤ B)
    (hx : 2^L ≤ x) (hx' : x ≤ 2^(L+1)) (eq : SparseEq J K L x y a B) :
    ∃ (T : ℚ) (U : Finset ℕ) (W : ℕ → ℤ),
      2^(L-300*G) ≤ T ∧ T ≤ 2^(L-300*G+1) ∧ U ⊆ range M ∧ s*(M-U.card) ≤ M ∧
      (∀ i ∈ U, |(W i:ℚ) - T*r^i| * 2^(100*G) ≤ 1) ∧
      ∀ i ∈ U, i+1 ∈ U → (W (i+1):ℚ) = r * W i := by
  classical
  obtain ⟨D,c,u,j,hD,hD',ht,he⟩ := eq
  obtain ⟨b,hb,U,hU,hd,sep⟩ := select_dense (G:=2500*G) (M:=M) j v s
  obtain ⟨q,hq,hq'⟩ := anchor b
  obtain ⟨H,hH,hH',lo,hi⟩ := normalize hG hL hq hq' hD (hD'.trans hK) hx hx'
  have hscale (i : ℕ) : scaleAt (q+t*i) (b+v*i) = scaleAt q b * r^i := by
    rw [hstep]
    simp only [scaleAt,pow_add,pow_mul,div_pow]
    field_simp
  let f (i : ℕ) := scaleAt q b * r^i * (D*x + early c u j (2500*G) (b+v*i)) / 2^H
  have ex (i : ℕ) : ∃ w : ℤ, i ∈ U → f i = w := by
    by_cases h : i ∈ U
    swap
    · exact ⟨0,fun hi => (h hi).elim⟩
    have hi := mem_range.mp (hU h)
    obtain ⟨w,hw⟩ := integer_sample hK ht he (sample_room hG hs hb hv hi hB)
      (sep i h) hH' (q:=q+t*i) (by rw [hscale]; exact (travel hM hi hq hq' hr hr').1)
    rw [hscale] at hw
    exact ⟨w,fun _ => hw⟩
  choose W hW using ex
  refine ⟨_,U,W,lo,hi,hU,hd,?_,?_⟩
  · intro i h
    obtain ⟨p,p'⟩ := travel hM (mem_range.mp (hU h)) hq hq' hr hr'
    have hearly := early_bound (i:=u) (j:=j) (c:=c) hJ hK
      (fun z => ⟨(ht z).1,(ht z).2.2.2.2⟩) (2500*G) (b+v*i)
    rw [← hW i h,show scaleAt q b*(D*x)/2^H * r^i =
      scaleAt q b * r^i * (D*x)/2^H by ring]
    exact error_estimate p p' hearly hH
  intro i h h'
  rw [← hW i h,← hW (i+1) h']
  unfold f
  rw [Nat.mul_succ,← Nat.add_assoc,same_early c u hv (sep _ h),pow_succ]
  ring

end Bounds.Entropy
