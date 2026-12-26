import Bounds.BasinPressureDiscount

/-!
# A bounded multiplicative cost at every split for fixed tilt

The bound is uniform in the number and values of previously fixed bits.
The comparison constant is O((1+1/θ)^2), independent of the horizon.
-/
noncomputable section
namespace Bounds.BasinMean
open Density RelaxedCollatz Real Finset
open scoped Classical

variable {n k K : ℕ} {θ : ℝ}

def toll (K : ℕ) (θ : ℝ) (i n d k x : ℕ) :=
  ∑ f ∈ range (K+2*k+1), ticket θ i n d k f x

def restartMoment (θ : ℝ) (i n d : ℕ) :=
  avg n (fun x => exp (-θ*count i n d x))

private theorem avg_sum (n m : ℕ) (f : ℕ → ℕ → ℝ) :
    avg n (fun x => ∑ a ∈ range m, f a x) = ∑ a ∈ range m, avg n (f a) := by
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv,sum_mul]

theorem pointwise (hw : CrossingWindows K) (ht : 0 < θ) (i n d x : ℕ) :
    exp (-θ*count i n d x) ≤ moment n (-θ) + ∑ k ∈ range (n+1), toll K θ i n d k x := by
  have hn (k f : ℕ) : 0 ≤ ticket θ i n d k f x := mul_nonneg (exp_pos _).le (exp_pos _).le
  have h₀ (k : ℕ) : 0 ≤ toll K θ i n d k x := sum_nonneg fun f _ => hn k f
  rcases le_or_gt (3^(count i n d x)) (2^n) with h|h
  · have hb : best (i+n) (d+2^i*x) ≤ best i (d+2^i*x) + count i n d x := by
      rw [best_shift,count_add]
    obtain ⟨k,hk,f,hf,hs⟩ := hw _ _ _ _ h hb
    apply le_add_of_nonneg_of_le (moment_nonneg ..)
    apply le_trans _ (single_le_sum (f:=fun k => toll K θ i n d k x)
      (fun k _ => h₀ k) (mem_range.mpr (Nat.lt_succ_of_le hk)))
    apply le_trans _ (single_le_sum (f:=fun f => ticket θ i n d k f x)
      (fun f _ => hn k f) (mem_range.mpr (Nat.lt_succ_of_le hf)))
    simp only [ticket]
    rw [←exp_add,exp_le_exp,←mul_add]
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast hs) (by linarith)
  exact le_add_of_le_of_nonneg (no_cross ht h) (sum_nonneg (fun k _ => h₀ k))

theorem toll_avg (K : ℕ) (ht : 0 < θ) (hk : k ≤ n) (i d : ℕ) :
    avg n (toll K θ i n d k) ≤ ((k:ℝ)+1)*ratioTilt θ^k*(exp 2*(K+3)*moment n (-θ)) := by
  unfold toll
  rw [avg_sum]
  simp only [ticket_avg θ hk,sum_const,card_range,nsmul_eq_mul]
  push_cast
  apply le_trans (mul_le_mul_of_nonneg_left (discounted ht hk) (by positivity))
  have he : (K:ℝ)+2*k+1 ≤ (k+1:ℝ)*(K+3) := by
    linarith only [Nat.cast_nonneg (α:=ℝ) k,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg (α:=ℝ) K)]
  have hr : 0 < ratioTilt θ := exp_pos _
  have hm := positive ht.le n
  exact (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ exp 2*ratioTilt θ^k*moment n (-θ))).trans_eq (by ring)

theorem restart_upper (hw : CrossingWindows K) (ht : 0 < θ) (i n d : ℕ) :
    restartMoment θ i n d ≤ factor K θ * moment n (-θ) := by
  apply le_trans (avg_mono n (pointwise hw ht i n d))
  rw [avg_plus,avg_const,avg_sum]
  apply le_trans (add_le_add le_rfl (sum_le_sum fun k hk =>
    toll_avg K ht (Nat.le_of_lt_succ (mem_range.mp hk)) i d))
  rw [←sum_mul]
  have h := geometric_linear (exp_pos _).le (ratioTilt_lt ht) (n+1)
  have hm := positive ht.le n
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ exp 2*(K+3)*moment n (-θ))))
  unfold factor ratioTilt
  exact le_of_eq (by ring)

theorem restart_lower (ht : 0 ≤ θ) (i n d : ℕ) :
    moment n (-θ) ≤ restartMoment θ i n d := by
  obtain ⟨y,hy⟩ := inherited i n d
  have ho : 3^(best i d)%2 ≠ 0 := by rw [three_pow_odd]; decide
  rw [moment,←avg_odd (fun x => exp (-θ*best n x)) (fun x => by simp only [best_mod]) y _ ho]
  exact avg_mono n fun x => exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (by exact_mod_cast hy x) (by linarith))

theorem restart_compare :
    ∃ K : ℕ, ∀ θ : ℝ, 0 < θ → ∀ i n d : ℕ,
      moment n (-θ) ≤ restartMoment θ i n d ∧
      restartMoment θ i n d ≤ factor K θ * moment n (-θ) := by
  obtain ⟨K,h⟩ := windows
  exact ⟨K,fun _ ht _ _ _ => ⟨restart_lower ht.le ..,restart_upper h ht ..⟩⟩

#print axioms restart_compare
end Bounds.BasinMean
