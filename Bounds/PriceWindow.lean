import Bounds.PriceExponential

/-!
# Uniform lower-tail control over a fixed multiplicative window

Compare the mean with upper-tail concentration at a single halving
horizon. Then use monotonicity to pass to a finite grid. All counts
are exact dyadic averages and need no independence between horizons.
-/

noncomputable section
namespace Bounds.Price
open Density Real Finset Filter
open scoped Classical Topology

private theorem cheap_mass (t : ℝ) (ht : 0 ≤ t) (p : ℝ) {q : ℝ} (hq : μ t ≤ q)
    {b B : ℕ} (hb : 0 < b) (hB : b ≤ B) :
    mass (2^B) (fun x => (A t b x:ℝ) ≤ p*b) * (μ t-p) ≤
      (2:ℝ)^B*(q-μ t) + mass (2^B) (Over t q b) := by
  have hm : μ t*b ≤ avg B (fun x => A t b x) := by
    have hh : avg B (fun x => A t b x) = mean t b := by
      nth_rw 1 [show B = b+(B-b) by omega]
      exact avg_large _ _ (fun x => by rw [A_mod t ht])
    rw [hh]
    exact μ_mean t ht _
  unfold avg at hm
  rw [le_div_iff₀ (by positivity)] at hm
  have hs (x : ℕ) : (A t b x:ℝ) +
      (if (A t b x:ℝ) ≤ p*b then 1 else 0) * (μ t-p) * b ≤
      q*b + (if Over t q b x then 1 else 0)*b := by
    have hq' : 0 ≤ q := (μ_nonneg t ht).trans hq
    have hb' : (0:ℝ) ≤ b := by positivity
    by_cases h : (A t b x:ℝ) ≤ p*b
    · rw [if_pos h]
      split <;> linarith [mul_le_mul_of_nonneg_right hq hb']
    rw [if_neg h]
    split
    · linarith [A_bound t ht b x,
        mul_nonneg hq' hb']
    · next h' => simpa using le_of_not_gt (show ¬ q*b < (A t b x:ℝ) from h')
  have h := sum_le_sum (s:=range (2^B)) (fun x _ => hs x)
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← sum_mul,← sum_mul,sum_const,
    card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [mass_eq,mass_eq]
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hb : (0:ℝ) < b)
  linarith only [hm,h]

/-- For large b, the chance of using weighted cost at most p b in b halvings
is small, uniformly in the number of extra sampled bits. -/
theorem cheap_single (t : ℝ) (ht : 0 ≤ t) {p : ℝ} (hp : p < μ t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ B : ℕ, b ≤ B →
      mass (2^B) (fun x => (A t b x:ℝ) ≤ p*b) ≤ (2:ℝ)^B*ε := by
  let δ := ε*(μ t-p)/2
  have hd : 0 < δ := by unfold δ; have := sub_pos.mpr hp; positivity
  obtain ⟨c,hc,h⟩ := over_bound t ht (show μ t < μ t+δ by linarith)
  have htend : Tendsto (fun b : ℕ => 2*exp (-c*b)) atTop (𝓝 0) := by
    have h' := tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
    simpa [Function.comp_def,neg_mul] using h'.const_mul 2
  filter_upwards [eventually_gt_atTop 0,h,htend.eventually (gt_mem_nhds hd)] with b hb h' hδ
  intro B hB
  have hoe : mass (2^B) (Over t (μ t+δ) b) ≤ (2:ℝ)^B*δ := by
    have hv := h' (2^B)
    push_cast at hv
    have hv' : (2:ℝ)^b ≤ 2^B := pow_le_pow_right₀ (by norm_num) hB
    have hδ' : 2*exp (-c*b) ≤ δ := le_of_lt hδ
    linarith only [hv,mul_le_mul_of_nonneg_right hv' (exp_pos (-c*b)).le,
      mul_le_mul_of_nonneg_left hδ' (show (0:ℝ) ≤ 2^B by positivity)]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hp)
  have h₁ := cheap_mass t ht p (show μ t ≤ μ t+δ by linarith) hb hB
  unfold δ at h₁ hoe
  linarith only [h₁,hoe]

private theorem grid (t : ℝ) (ht : 0 ≤ t) {p q : ℝ} (hp : 0 < p) (hq : p < q)
    {k n j C x : ℕ} (hk : 0 < k) (hk' : p ≤ (q-p)*k)
    (hn : k ≤ n) (hj : n ≤ j) (hj' : j ≤ C*n) (h : (A t j x:ℝ) ≤ p*j) :
    ∃ i < 2*C*k+1, n+i*(n/k) ≤ C*n ∧
      (A t (n+i*(n/k)) x:ℝ) ≤ q*(n+i*(n/k) : ℕ) := by
  let m := n/k
  let i := (j-n)/m
  have hm : 0 < m := Nat.div_pos hn hk
  have him : i*m ≤ j-n := Nat.div_mul_le_self ..
  have hnear : j ≤ n+i*m+m := by
    have hl := Nat.lt_mul_div_succ (j-n) hm
    rw [Nat.mul_succ,mul_comm m] at hl
    unfold i at *
    omega
  have hin : n ≤ 2*k*m := by
    have hl := Nat.lt_mul_div_succ n hk
    rw [Nat.mul_succ] at hl
    have hm' : k ≤ k*m := Nat.le_mul_of_pos_right _ hm
    rw [mul_assoc]
    unfold m at *
    omega
  have hi : i < 2*C*k+1 := by
    apply Nat.lt_succ_of_le
    apply Nat.le_of_mul_le_mul_right _ hm
    linarith only [him.trans (Nat.sub_le _ _), hj', Nat.mul_le_mul_left C hin]
  have hej : n+i*m ≤ j := by omega
  refine ⟨i,hi,hej.trans hj',?_⟩
  have hA := A_mono t ht hej x
  have h₁ : (j:ℝ) ≤ ↑(n+i*m) + m := by exact_mod_cast hnear
  have h₂ : (k:ℝ)*m ≤ ↑(n+i*m) := by
    exact_mod_cast (Nat.mul_div_le n k).trans (Nat.le_add_right n (i*m))
  have h₃ := mul_le_mul_of_nonneg_left h₁ hp.le
  have h₄ := mul_le_mul_of_nonneg_right hk' (show (0:ℝ) ≤ m by positivity)
  have h₅ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hq.le)
  change (A t (n+i*m) x:ℝ) ≤ q*↑(n+i*m)
  linarith only [hA,h,h₃,h₄,h₅]

/-- Uniform lower tail over an entire fixed multiplicative window. -/
theorem cheap_window (t : ℝ) (ht : 0 ≤ t) {p : ℝ} (hp : 0 < p) (hp' : p < μ t) (C : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      mass (2^(C*n)) (fun x => ∃ j : ℕ, n ≤ j ∧ j ≤ C*n ∧
        (A t j x:ℝ) ≤ p*j) ≤ (2:ℝ)^(C*n)*ε := by
  obtain ⟨q,hq,hq'⟩ := exists_between hp'
  obtain ⟨k,hk⟩ := exists_nat_gt (p/(q-p))
  have hk' : p ≤ (q-p)*k := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (sub_pos.mpr hq)).mp hk).le
  have hk₀ : 0 < k := by
    exact_mod_cast (div_pos hp (sub_pos.mpr hq)).trans hk
  let H := 2*C*k+1
  have hH : (0:ℝ) < H := by unfold H; positivity
  obtain ⟨b,hb⟩ := eventually_atTop.1 (cheap_single t ht hq' (div_pos he hH))
  filter_upwards [eventually_ge_atTop b,eventually_ge_atTop k] with n hn hn'
  let m := fun i : ℕ => n+i*(n/k)
  let P := fun i x => m i ≤ C*n ∧ (A t (m i) x:ℝ) ≤ q*m i
  refine le_trans (mass_bind (H:=H) (r:=(2:ℝ)^(C*n)*(ε/H)) P ?_ ?_) ?_
  · intro x _ hx
    obtain ⟨j,hj,hj',h⟩ := hx
    exact grid t ht hp hq hk₀ hk' hn' hj hj' h
  · intro i _
    by_cases hi : m i ≤ C*n
    · exact (mass_mono le_rfl (fun _ _ h => h.2)).trans
        (hb _ (hn.trans (Nat.le_add_right n _)) _ hi)
    · rw [mass_zero (fun _ _ h => hi h.1)]
      positivity
  · field_simp
    exact le_rfl

end Bounds.Price
