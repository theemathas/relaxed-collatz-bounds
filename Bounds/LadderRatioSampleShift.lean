import Bounds.LadderRatioSampleRead

/-! Transfer of a short integer recurrence across a geometric sample. -/

namespace Bounds.Ratio
open Polynomial Finset

def Approx (W : ℕ → ℤ) (T : ℕ) (r : ℚ) (H N : ℕ) : Prop :=
  ∀ i < N, 2^H * |(T:ℚ)*r^i - (W i:ℚ)| ≤ 1

variable {N T H K P : ℕ} {W : ℕ → ℤ} {r : ℚ} {p : ℤ[X]}

theorem read_integer (W : ℕ → ℤ) (p : ℤ[X]) (j : ℕ) :
    ∃ z : ℤ, readAt W j (rat p) = z := by
  refine ⟨∑ i ∈ range (p.natDegree+1), p.coeff i * W (i+j),?_⟩
  rw [readAt_range _ _ (N:=p.natDegree+1) (by rw [degree_rat]; omega)]
  simp only [coeff_rat,Int.cast_sum,Int.cast_mul]

theorem Approx.bound (h : Approx W T r H N)
    {j : ℕ} (hj : p.natDegree+j < N)
    (hp : Small p P) :
    2^H * |r^j*(T*eval r (rat p))-readAt W j (rat p)| ≤ 2^(P+N) := by
  let b := p.natDegree+1
  have hdeg : (rat p).natDegree < b := by rw [degree_rat]; unfold b; omega
  have hev : eval r (rat p) =
      ∑ i ∈ range b, (rat p).coeff i * r^i := by
    rw [eval_eq_sum]
    exact Polynomial.sum_over_range' _ (f:=fun i x => x*r^i)
      (fun _ => zero_mul _) _ hdeg

  rw [hev, readAt_range _ _ hdeg,mul_sum,mul_sum,← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ _i ∈ range b, (2:ℚ)^P := by
      apply sum_le_sum
      intro i hi
      have hi' : i+j < N := by
        have := mem_range.mp hi
        unfold b at this
        omega
      rw [show r^j*(T*((rat p).coeff i*r^i))-(rat p).coeff i*W (i+j) =
          (rat p).coeff i * (T*r^(i+j)-W (i+j)) by rw [pow_add]; ring,
          abs_mul,mul_left_comm]
      exact (mul_le_of_le_one_right (abs_nonneg _) (h _ hi')).trans (hp.cast _)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,pow_add,mul_comm ((2:ℚ)^P)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast ((by unfold b; omega : b ≤ N).trans Nat.lt_two_pow_self.le)

theorem Approx.recurs (h : Approx W T r H N) (hr : 1 ≤ r) (hr' : r ≤ 3)
    (hK : 2*K+2 ≤ N) (hP : P + 3*N + 2 ≤ H)
    (hd : p.natDegree ≤ K) (hp : Small p P) (h₀ : readAt W 0 (rat p) = 0) :
    Recurs W K (rat p) := by
  have hstart := h.bound (j:=0) (p:=p) (by omega) hp
  rw [pow_zero,one_mul,h₀,sub_zero] at hstart
  intro j hj
  have hrj : |r^j| ≤ 2^(2*N) := by
    rw [abs_of_nonneg (pow_nonneg (by linarith) _),pow_mul]
    exact (pow_le_pow_left₀ (by linarith) (show r ≤ 2^2 by linarith) j).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have h₁ := h.bound (j:=j) (p:=p) (by omega) hp
  have h₂ : 2^H * |r^j * (T * eval r (rat p))| ≤ 2^(P+3*N) := by
    rw [abs_mul,mul_left_comm,show P+3*N=2*N+(P+N) by omega,pow_add]
    exact mul_le_mul hrj hstart (by positivity) (by positivity)
  have h₃ : 2^H * |readAt W j (rat p)| < 2^H := by
    have ht : |readAt W j (rat p)| ≤ |r^j * (T * eval r (rat p))| +
        |r^j * (T * eval r (rat p)) - readAt W j (rat p)| := by
      simpa only [sub_sub_cancel] using abs_sub
        (r^j * (T * eval r (rat p))) (r^j * (T * eval r (rat p)) - readAt W j (rat p))
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_lt ?_
    rw [mul_add]
    refine (add_le_add h₂ h₁).trans_lt ?_
    have hs : (2:ℚ)^(P+N) ≤ 2^(P+3*N) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    refine lt_of_lt_of_le ?_ (pow_le_pow_right₀ (by norm_num) hP)
    rw [pow_add (2:ℚ) (P+3*N) 2]
    linarith [show 0 < (2:ℚ)^(P+N) by positivity]
  obtain ⟨z,hz⟩ := read_integer W p j
  rw [hz] at h₃ ⊢
  by_contra! hne
  have hbig : (1:ℚ) ≤ |(z:ℚ)| := by
    exact_mod_cast Int.one_le_abs (show z ≠ 0 by exact_mod_cast hne)
  exact h₃.not_ge (le_mul_of_one_le_right (by positivity) hbig)

theorem Approx.size (h : Approx W T r H N) (hr : 1 ≤ r) (hr' : r ≤ 3)
    (hT : 1 ≤ T) {L : ℕ} (hT' : T ≤ 2^(2*L)) (hN : N ≤ L) :
    ∀ i < N, 0 ≤ W i ∧ W i ≤ (2:ℤ)^(4*L+1) := by
  intro i hi
  have h₁ : |(T:ℚ)*r^i - W i| ≤ 1 :=
    (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans (h _ hi)
  have h₂ : (1:ℚ) ≤ T*r^i := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hT) (one_le_pow₀ hr)
  have h₃ : (T:ℚ)*r^i ≤ 2^(4*L) := by
    rw [show 4*L=2*L+2*L by omega,pow_add]
    apply mul_le_mul (by exact_mod_cast hT') _ (pow_nonneg (by linarith) _) (by positivity)
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by linarith) (show r ≤ 2^2 by linarith) i).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [abs_le] at h₁
  have hw : (0:ℚ) ≤ W i ∧ (W i:ℚ) ≤ 2^(4*L+1) := by
    rw [pow_succ]
    constructor <;> linarith [show (1:ℚ) ≤ 2^(4*L) by exact one_le_pow₀ (by norm_num)]
  exact_mod_cast hw

theorem Approx.tiny (h : Approx W T r H N) (hT : 1 ≤ T)
    {E : ℕ} (he : P + N + E*p.natDegree < H) (hd : p.natDegree < N)
    (hp : Small p P) (h₀ : readAt W 0 (rat p) = 0) :
    ((2:ℚ)^E)^p.natDegree * |eval r (rat p)| < 1 := by
  have h₁ := h.bound (j:=0) (p:=p) (by omega) hp
  rw [pow_zero,one_mul,h₀,sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h₁
  have h₂ : 2^H * |eval r (rat p)| ≤ 2^(P+N) := by
    refine le_trans ?_ h₁
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hT)) (by positivity)
  apply lt_of_mul_lt_mul_left _ (show (0:ℚ) ≤ 2^H by positivity)
  rw [mul_one, mul_left_comm, ← pow_mul]
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_lt ?_
  rw [← pow_add]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

end Bounds.Ratio
