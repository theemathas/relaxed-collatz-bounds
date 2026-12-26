import Bounds.PrefixCheck
import Bounds.PrefixFinish
import Bounds.LadderSingleSpeed

/-! Compare with the same lift of one. Both searches are performed
with a finite step bound. There are no real numbers in this test. -/
namespace Bounds.Prefix
open Real Density Trade Filter Finset

def vote (d E M y : ℕ) : Bool :=
  (List.range (100*M+1)).all fun T =>
    !search T (1+2^M*y) 0 M || search (T+M/100) (d+2^M*y) E M

noncomputable section

variable {d E M y : ℕ} {C : ℝ}

theorem vote_spec (hd : 0 < d) :
    vote d E M y = true ↔
      ∀ T, T ≤ 100*M → can (1+2^M*y) 0 M T → can (d+2^M*y) E M (T+M/100) := by
  rw [vote,List.all_eq_true]
  apply forall_congr'
  intro T
  rw [List.mem_range,Nat.lt_succ_iff,
    ← search_spec (show 0 < 1+2^M*y by positivity),← search_spec (show 0 < d+2^M*y by positivity)]
  cases search T (1+2^M*y) 0 M <;> simp

def base := rate (2*log 2)

lemma gap : base+1/50 < rate (log (7/2)) := by
  have h : 10*log (7/2) < 19*log 2 := by
    have hh := log_lt_log (by norm_num : (0:ℝ)<(7/2)^10)
      (by norm_num : ((7:ℝ)/2)^10 < 2^19)
    rw [log_pow,log_pow] at hh
    norm_num at hh
    exact hh
  have hv : 10/19 < fraction (log (7/2)) :=
    (lt_div_iff₀ (log_pos (by norm_num : (1:ℝ)<7/2))).mpr (by linarith only [h])
  have h₁ : 0 < speed*log 3 := mul_pos speed_pos (log_pos (by norm_num))
  unfold base rate tailBits
  rw [half]
  linarith only [hv,mul_lt_mul_of_pos_right (show 1/2 < fraction (log (7/2)) by
    linarith only [hv]) h₁]

lemma upper_base : base + 1/400 ≤ 100 := by
  have h := (Price.speed_spec (r:=0) le_rfl).2.1
  rw [Price.speed_free,Price.response_half] at h
  have hu : speed ≤ 10.5 := h.trans Single.benchmark_bounds.2.1
  have hk : log 2+log 3/2 ≤ 2 := by linarith only [log_two_lt_d9,Drift.log_three_upper]
  rw [base,benchmark,cutoff]
  linarith only [hu,mul_le_mul_of_nonneg_left hk speed_pos.le]

theorem yes (hd : 0 < d) (hm : 200 ≤ M)
    (h : fast d E (base+1/400) M y) (k : ¬ fast 1 0 (base-1/400) M y) :
    vote d E M y = true := by
  obtain ⟨a,z,e,q,he,h⟩ := h
  apply (vote_spec hd).mpr
  rintro T _ ⟨i,w,f,p,hf,ht⟩
  have h₁ : (base-1/400)*M < (T:ℝ) := by
    by_contra! hk
    exact k ⟨_,_,_,p,hf,le_trans (by exact_mod_cast ht) hk⟩
  have hh : (M:ℝ) ≤ 200*↑(M/100:ℕ) := by
    exact_mod_cast (show M ≤ 200*(M/100) by omega)
  refine ⟨_,_,_,q,he,?_⟩
  exact_mod_cast (show (a:ℝ)+M+tau z ≤ T+↑(M/100:ℕ) by linarith only [h,hh,h₁])

theorem no (hd : 0 < d)
    (h : ¬ fast d E (base+1/50) M y) (k : fast 1 0 (base+1/400) M y) :
    vote d E M y ≠ true := by
  obtain ⟨i,w,f,p,hf,hk⟩ := k
  intro hv
  have ht : i+M+tau w ≤ 100*M := by
    exact_mod_cast hk.trans (mul_le_mul_of_nonneg_right upper_base (Nat.cast_nonneg M))
  obtain ⟨a,z,e,q,he,hq⟩ := (vote_spec hd).mp hv _ ht ⟨_,_,_,p,hf,le_rfl⟩
  apply h
  refine ⟨_,_,_,q,he,?_⟩
  have h₁ : (a:ℝ)+M+tau z ≤ i+M+tau w+↑(M/100:ℕ) := by exact_mod_cast hq
  have hh : 100*↑(M/100:ℕ) ≤ (M:ℝ) := by exact_mod_cast Nat.mul_div_le M 100
  linarith only [hh,h₁,hk,Nat.cast_nonneg (α:=ℝ) M]

end
end Bounds.Prefix
