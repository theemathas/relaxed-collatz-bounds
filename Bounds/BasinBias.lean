import Bounds.BasinMeanWindow
/-!
# From uniform conditional first moments to simultaneous local estimates

Choose a block size 2^k below the fourth root. The signed conditional
bias at that size gives exponential moments with either sign, by
conditioning on complete earlier blocks.
-/
noncomputable section
namespace Bounds.BasinMean
open Real Density Filter Finset
open scoped Classical

def BiasRate : Prop :=
  ∃ δ K : ℝ, 0<δ ∧ 0<K ∧ ∀ n : ℕ, 1≤n → ∀ i d : ℕ, d < 2^i →
    |avg n (inc i n d)| ≤ K*(n:ℝ)^(1-δ)

private theorem bias_scale {δ K : ℝ} (hd : 0<δ) (hK : 0<K)
    (h : ∀ n : ℕ, 1≤n → ∀ i d : ℕ, d < 2^i →
      |avg n (inc i n d)| ≤ K*(n:ℝ)^(1-δ)) :
    ∃ η : ℝ, 0 < η ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ (m : ℕ) (u : ℝ), 1 ≤ m ∧ m^4 ≤ n ∧ 0 < u ∧ u ≤ 1 ∧ 1 ≤ u*m ∧
      u*(n:ℝ)^η ≤ 2 ∧ ∀ i d : ℕ, d < 2^i →
        |avg m (inc i m d)| ≤ 10*(K+1)*(u*m) := by
  let r := max (1/2:ℝ) ((2:ℝ)^(-δ))
  have hr : 1/2 ≤ r := by unfold r; exact le_max_left _ _
  have hr' : r < 1 := max_lt (by norm_num)
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hd))
  have hp : 0 < r := by linarith
  obtain ⟨η,hη,g⟩ := power_scale (L:=2) (by decide) hr hr'
  refine ⟨η,hη,?_⟩
  intro n hn
  obtain ⟨k,hl,hu,ht⟩ := g n hn
  have hk : 1 ≤ (2:ℕ)^k := one_le_pow₀ (by decide)
  refine ⟨2^k,r^k,hk,hl,by positivity,pow_le_one₀ hp.le hr'.le,by simpa using hu,ht,?_⟩
  intro i d hi
  apply (h _ hk i d hi).trans
  push_cast
  rw [show 1-δ=(-δ)+1 by ring,rpow_add (by positivity),rpow_one,
    ←rpow_natCast_mul (by norm_num),mul_comm (k:ℝ),rpow_mul_natCast (by norm_num)]
  exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (show (2:ℝ)^(-δ) ≤ r by unfold r; exact le_max_right _ _) _)
    (by positivity)) (by positivity) (by positivity)

/-- Both tails even after fixing every previously exposed bit. -/
theorem restart_tail (hb : BiasRate) :
    ∃ C η A : ℝ, 1 ≤ C ∧ 0 < η ∧ 0 < A ∧ ∀ n : ℕ, 1 ≤ n → ∀ i d : ℕ, d < 2^i →
    mass (2^n) (fun x => A*(n:ℝ)^(1-η) ≤ |inc i n d x|) ≤
      2^n*((1+C)*exp (-(n:ℝ)^(1/4:ℝ))) := by
  obtain ⟨δ,K,hδ,hK,h⟩ := hb
  obtain ⟨η,hη,g⟩ := bias_scale hδ hK h
  let C := K+1
  have hc : 1 ≤ C := by unfold C;linarith
  have hp : 0<C := zero_lt_one.trans_le hc
  refine ⟨C,η,(10*C+3)*2,hc,hη,by positivity,?_⟩
  intro n hn i d hd
  obtain ⟨m,u,hm,hl,hu,hu',h₀,h₁,hs⟩ := g n hn
  apply window_of_mgf hc hm hl hu h₀ (inc i n d)
  · intro t ht he
    have h₁ := mgf_conditioned hc hm hu hu' hs (s:=t) (by rw [abs_of_pos ht,he]) n hd
    have h₂ := mgf_conditioned hc hm hu hu' hs (s:=-t) (by rw [abs_neg,abs_of_pos ht,he]) n hd
    rw [abs_of_pos ht] at h₁
    rw [abs_neg,abs_of_pos ht] at h₂
    rw [avg_plus,add_mul,one_mul]
    exact add_le_add h₁ (h₂.trans (le_mul_of_one_le_left (exp_pos _).le hc))
  have h₂ : (0:ℝ)<n := by exact_mod_cast hn
  rw [rpow_sub h₂,rpow_one,←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₁
    (by positivity : 0 ≤ (10*C+3)*n)]

/-- Both tails for the complete finite horizon. -/
theorem score_tail (hb : BiasRate) :
    ∃ C η A : ℝ, 1 ≤ C ∧ 0 < η ∧ 0 < A ∧ ∀ n : ℕ, 1 ≤ n →
    mass (2^n) (fun x => A*(n:ℝ)^(1-η) ≤ |score n x|) ≤
      2^n*((1+C)*exp (-(n:ℝ)^(1/4:ℝ))) := by
  obtain ⟨C,η,A,hc,hη,hA,h⟩ := restart_tail hb
  exact ⟨C,η,A,hc,hη,hA,fun n hn => by simpa only [inc_zero] using h n hn 0 0 (by simp)⟩

theorem accurate_of_bias (hb : BiasRate) :
    ∃ j : ℕ, 4 ≤ j ∧ ∃ K : ℝ, 0<K ∧ ∀ᶠ u : ℝ in atTop,
      ∀ M : ℕ, mass M (Bad K u (windowSize j u)) ≤
        (M+(2^(windowSize j u):ℕ))*exp (-(1/2)*u) := by
  obtain ⟨_,_,_,hc,hη,hK,h⟩ := score_tail hb
  exact accurate_of_tail hc hη hK h

#print axioms accurate_of_bias
end Bounds.BasinMean
