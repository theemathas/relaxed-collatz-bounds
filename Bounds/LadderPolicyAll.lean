import Bounds.LadderPolicyBound

/-!
# From odd starts to all starts

At an even input the score lies between that of the half-sized input
and that score plus one. Sum this relation without dyadic rounding.
-/

noncomputable section
namespace Bounds.Plan
open Real Density Finset Clock Variable
open scoped Classical

variable {N R L M x : ℕ} {K : ℝ}

def total (N R : ℕ) := ∑ x ∈ range N, (score R x:ℝ)

theorem even (x R : ℕ) :
    score R x ≤ score R (2*x) ∧ score R (2*x) ≤ 1+score R x := by
  have he : Prefix.ordinary^[1] (2*x) = x := by simp [Prefix.ordinary]
  have h := cost R (2*x) 1
  rw [he] at h
  refine ⟨?_,h⟩
  rcases Nat.eq_zero_or_pos (clock R (2*x)) with ht|ht
  · rw [←at_clock R (2*x),ht,fee]
    simp only [Function.iterate_zero_apply,zero_add]
    exact (now _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.log_mono_right (by omega : x ≤ 2*x)) _))
  rw [optimal (show 1 ≤ clock R (2*x) from ht),he]
  omega

theorem split (hl : M ≤ L) (hu : L ≤ M+1) :
    total (L+M) R = (∑ i ∈ range L, (score R (2*i):ℝ))+
      ∑ i ∈ range M, (score R (2*i+1):ℝ) := by
  rcases eq_or_lt_of_le hl with h|h
  · subst L
    rw [total,←two_mul,sum_even_odd]
  have he : L=M+1 := by omega
  rw [he,show M+1+M=2*M+1 by omega,total,sum_range_succ,sum_even_odd,
    sum_range_succ _ M]
  ring

theorem sums (hl : M ≤ L) (hu : L ≤ M+1) (hm : 0<M) :
    total L R + M*avg M R ≤ total (L+M) R ∧
      total (L+M) R ≤ total L R + L + M*avg M R := by
  have he : M*avg M R = ∑ x ∈ range M, (score R (2*x+1):ℝ) := by
    rw [avg,mul_div_cancel₀ _ (by positivity : (M:ℝ)≠0)]
  rw [split hl hu,he]
  constructor
  · exact add_le_add_left (sum_le_sum fun i _ => Nat.cast_le.mpr (even i R).1) _
  apply add_le_add_left
  apply le_trans (b:= ∑ i ∈ range L, ((score R i:ℝ)+1))
  · apply sum_le_sum
    intro i _
    exact_mod_cast (even i R).2.trans_eq (Nat.add_comm ..)
  simp [total,sum_add_distrib]

theorem target (hm : 0<M) (h : M ≤ N) (h' : N ≤ 3*M) :
    rate*log M ≤ rate*log N ∧ rate*log N ≤ rate*log M+60 := by
  have hn : 0<N := hm.trans_le h
  have h₁ := log_le_log (by positivity) ((Nat.cast_le (α:=ℝ)).mpr h')
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by positivity) (by positivity)] at h₁
  exact ⟨mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr hm)
    (Nat.cast_le.mpr h)) rate_pos.le,by
    linarith only [mul_le_mul_of_nonneg_left h₁ rate_pos.le,rate_le,
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
        (by norm_num : (0:ℝ)<3)) rate_pos.le]⟩

theorem closed (hl : M ≤ L) (hu : L ≤ M+1) (hm : 0<M)
    (ho : |avg M R-rate*log M| ≤ K)
    (he : |total L R - L*(rate*log L)| ≤ L*(K+200)) :
    |total (L+M) R - (↑(L+M:ℕ):ℝ)*(rate*log (L+M:ℕ))| ≤ (↑(L+M:ℕ):ℝ)*(K+200) := by
  have h₀ : (L:ℝ) ≤ 2*M := by exact_mod_cast (show L ≤ 2*M by omega)
  let n := L+M
  obtain ⟨h₁,h₂⟩ := target (N:=n) (hm.trans_le hl) (by unfold n; omega) (by unfold n; omega)
  obtain ⟨h₃,h₄⟩ := target (N:=n) hm (by unfold n; omega) (by unfold n; omega)
  obtain ⟨h₅,h₆⟩ := sums (R:=R) hl hu hm
  obtain ⟨h₇,h₈⟩ := abs_le.mp he
  obtain ⟨h₉,h₁₀⟩ := abs_le.mp ho
  change |total (L+M) R - (↑(L+M:ℕ):ℝ)*(rate*log n)| ≤ _
  unfold n at h₁ h₂ h₃ h₄ ⊢
  push_cast at h₁ h₂ h₃ h₄ ⊢
  apply abs_le.mpr
  constructor
  · linarith only [h₀,h₅,h₇,mul_le_mul_of_nonneg_left h₉ (Nat.cast_nonneg M),
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg L),
      mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg M),Nat.cast_nonneg (α:=ℝ) M]
  linarith only [h₀,h₆,h₈,mul_le_mul_of_nonneg_left h₁₀ (Nat.cast_nonneg M),
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg L),
    mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg M),Nat.cast_nonneg (α:=ℝ) M]

theorem all (R : ℕ) (hr : 1 ≤ R) :
    ∃ C : ℝ, 0<C ∧ ∀ N, |total N R - N*(rate*log N)| ≤ N*C := by
  obtain ⟨K,hK,h⟩ := bounded R hr
  have hp : 0<K+200 := by linarith only [hK]
  refine ⟨K+200,hp,?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hn : N≤1
    · have hz : score R 0=0 := Nat.eq_zero_of_le_zero (by simpa using now R 0)
      interval_cases N
      · simp [total]
      simpa [total,hz] using hp.le
    let M := N/2
    let L := N-M
    have h₁ : L < N := by unfold L M; omega
    have h₂ : N=L+M := by unfold L M; omega
    rw [h₂]
    exact closed (by unfold L M; omega) (by unfold L M; omega)
      (by unfold M; omega) (h M) (ih L h₁)

#print axioms all
end Bounds.Plan
