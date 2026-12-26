import Bounds.LadderClockLevel

/-!
# Exponentially rare failures of uniform running cost control

Use the inverse-log loss only for small targets. For the complementary
case test short blocks directly at the successive marks.
-/

noncomputable section
namespace Bounds.Clock
open Real Density Variable Finset
open scoped Classical

variable {x z N T : ℕ} {M U d K c R : ℝ}

theorem sharp_rate : rate ≤ 12 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(4/3)⁻¹)
  rw [log_inv] at h
  unfold rate
  rw [div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<4/3))]
  norm_num at h
  linarith only [h]

theorem on_of_good (hz : (z:ℝ) = 10^24*M) (hm : 1 ≤ M)
    (ht : (T:ℝ) ≤ exp M) (hT : 30*log x ≤ T) (hg : ¬ Dangerous M T x) : On z x := by
  by_contra h
  obtain ⟨hx,h₁⟩ := above h
  have hl := log_nat_nonneg x
  have hp : 0 ≤ M := zero_le_one.trans hm
  have h₂ : 10^9*√(M*log x) ≤ log x := by
    apply le_of_sq_le_sq _ hl
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h₁.le hl,congrArg (·*log x) hz,
      mul_nonneg hp hl]
  have hf : Piece.fund M x ≤ T := by
    unfold Piece.fund
    linarith only [h₂,hT,mul_le_mul_of_nonneg_right sharp_rate hl,hl]
  obtain ⟨t,hy,hk⟩ := Piece.arrive hm ht hx (by linarith only [hl,hT]) hf hg
  refine h ⟨t,?_,?_⟩
  · have hy' : 0 < Prefix.ordinary^[t] x := by
      obtain ⟨a,b,p,_⟩ := Resample.ordinary_trace x t
      exact p.pos hx
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    rw [←log_le_log_iff (by positivity) (by positivity),log_pow]
    linarith only [hy,hz,hm,mul_le_mul_of_nonneg_left log2_bounds.1 (Nat.cast_nonneg z)]
  intro k hkt
  have hm' : M ≤ z := by linarith only [hz,hm]
  exact (hk k hkt).trans (add_le_add_right
    (mul_le_mul (by norm_num) (sqrt_le_sqrt (mul_le_mul_of_nonneg_right hm' hl))
      (sqrt_nonneg _) (by positivity)) _)

theorem large (hz : (z:ℝ) = 10^24*M) (hm : 1 ≤ M)
    (hroom : 1000*(1+log (log N)) ≤ M) :
    mass N (fun x => ¬ On z x) ≤ 4*N*exp (-M/4) := by
  by_cases h : ∃ x < N, ¬On z x
  · obtain ⟨x,hx,hx'⟩ := h
    obtain ⟨hx₀,hx₁⟩ := above hx'
    have hL : 1 ≤ log N := by
      linarith only [hx₁,hz,hm,log_le_log (Nat.cast_pos.mpr hx₀) (Nat.cast_le.mpr hx.le)]
    let T := ⌈30*log (N:ℝ)⌉₊
    have h₁ : 30*log N ≤ T := Nat.le_ceil _
    have h₂ : (T:ℝ) ≤ 30*log N+1 := (Nat.ceil_lt_add_one
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 30) (zero_le_one.trans hL))).le
    obtain ⟨ht,hd⟩ := transfer_room hL h₂ hroom
    refine le_trans (mass_mono le_rfl ?_) (danger_small hd hm N)
    intro y hy hp
    have hm' := log_le_log (Nat.cast_pos.mpr (above hp).1) (Nat.cast_le.mpr hy.le)
    exact Classical.byContradiction (fun hg =>
      hp (on_of_good hz hm ht (by linarith only [h₁,hm']) hg))
  rw [mass_zero (fun x hx hp => h ⟨x,hx,hp⟩)]
  positivity

theorem odd_bound :
    ∃ c K : ℝ, 0<c ∧ 0<K ∧ ∀ z N : ℕ,
      mass N (fun x => ¬On z (2*x+1)) ≤ (N:ℝ)*K*exp (-c*z) := by
  obtain ⟨U,a,A,hU,ha,hA,h⟩ := Ride.odd_bad
  let c := min a (1/10^27)
  have hc : 0<c := by unfold c; positivity
  let K := exp (U+10^24)+A*(1+exp 2)+20
  have hK : 0<K := by unfold K; positivity
  have hc₁ : c ≤ a := min_le_left ..
  have hc₂ : c ≤ 1/10^27 := min_le_right ..
  have hc₃ : c ≤ 1 := by linarith only [hc₂]
  refine ⟨c,K,hc,hK,?_⟩
  intro z N
  have hh (z : ℕ) : 0 ≤ (z:ℝ) := Nat.cast_nonneg _
  rcases le_total (z:ℝ) (U+10^24) with hz|hz
  · apply (mass_le ..).trans
    rw [mul_assoc]
    apply le_mul_of_one_le_right (by positivity : 0 ≤ (N:ℝ))
    have hu : exp (U+10^24) ≤ K := by
      unfold K
      linarith only [show 0 < A*(1+exp 2) by positivity]
    apply le_trans _ (mul_le_mul_of_nonneg_right hu (exp_pos _).le)
    rw [←exp_add]
    exact one_le_exp (by linarith only [hz,mul_le_mul_of_nonneg_right hc₃ (hh z)])
  by_cases hn : 2 ≤ N
  · have hp : 0 < N := by omega
    have hl := log_pos (show (1:ℝ) < N by exact_mod_cast hn)
    have hz₁ : 1 ≤ (z:ℝ) := by linarith only [hz,hU]
    let M := (z:ℝ)/10^24
    have hM : (z:ℝ) = 10^24*M := by unfold M; ring
    have hm : 1 ≤ M := by linarith only [hz,hM,hU]
    rcases le_total (1000*(1+log (log (2*N:ℕ)))) M with hr|hr
    · apply (Peak.odd_le (fun x => ¬ On z x) N).trans
      apply (large hM hm hr).trans
      have h₁ : 8 ≤ K := by
        unfold K
        linarith only [exp_pos (U+10^24),show 0 < A*(1+exp 2) by positivity]
      have h₂ : -M/4 ≤ -c*z := by
        linarith only [mul_le_mul_of_nonneg_right hc₂ (hh z),hM,hm]
      push_cast
      exact mul_le_mul (by linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg N)])
        (exp_le_exp.mpr h₂) (exp_pos _).le (by positivity)
    have hv : log (2*N:ℕ) ≤ 2*log N := by
      rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by positivity) (by positivity)]
      linarith only [log_le_log (by norm_num : (0:ℝ)<2)
        (show (2:ℝ) ≤ N by exact_mod_cast hn)]
    have h₁ := log_le_log (log_pos (show (1:ℝ)< ↑(2*N:ℕ) by exact_mod_cast
      (show 1 < 2*N by omega))) hv
    rw [log_mul (by positivity) hl.ne'] at h₁
    have h₂ : A/log N ≤ A*(exp 2*exp (-c*z)) := by
      rw [div_eq_mul_inv,←exp_add,←exp_log hl,←exp_neg]
      apply mul_le_mul_of_nonneg_left _ hA.le
      rw [exp_le_exp]
      linarith only [hr,h₁,hM,log2_bounds.2,mul_le_mul_of_nonneg_right hc₂ (hh z)]
    have h₃ : exp (-a*z) ≤ exp (-c*z) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc₁) (hh z))
    have h₄ : exp (-(z:ℝ)) ≤ exp (-c*z) := exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_right hc₃ (hh z)])
    apply (odd_mass hz₁ N).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold K
    linarith only [h N z z (by linarith only [hz] : U≤(z:ℝ)),h₂,
      mul_le_mul_of_nonneg_left h₃ hA.le,h₄,exp_pos (-c*z),
      mul_pos (exp_pos (U+10^24)) (exp_pos (-c*z))]
  rw [mass_zero (fun x hx h => h (ready
    ((show 2*x+1 ≤ 1 by omega).trans (one_le_pow₀ (by decide)))))]
  positivity

theorem all_bound :
    ∃ c K : ℝ, 0<c ∧ 0<K ∧ ∀ z N : ℕ,
      mass N (fun x => ¬On z x) ≤ (N:ℝ)*K*exp (-c*z) := by
  obtain ⟨c,K,hc,hK,h⟩ := odd_bound
  refine ⟨c,2*K,hc,by positivity,?_⟩
  intro z N
  have h₁ (n : ℕ) : mass (2^n) (fun x => ¬On z x) ≤ (2:ℝ)^n*K*exp (-c*z) := by
    induction n with
    | zero =>
      rw [mass_zero]
      · positivity
      intro x hx hx'
      exact hx' (ready ((show x ≤ 1 by simpa using hx.le).trans (one_le_pow₀ (by decide))))
    | succ n ih =>
      have he : mass (2^(n+1)) (fun x => ¬On z x) =
          mass (2^n) (fun x => ¬On z (2*x)) + mass (2^n) (fun x => ¬On z (2*x+1)) := by
        simp only [mass_eq,pow_succ',sum_even_odd]
      rw [he]
      have h₂ := (mass_mono (P:=fun x => ¬On z (2*x)) (Q:=fun x => ¬On z x) le_rfl
        (fun _ _ hx h => hx (even h))).trans ih
      apply (add_le_add h₂ (h z (2^n))).trans
      push_cast
      exact le_of_eq (by ring)
  rcases Nat.eq_zero_or_pos N with hN|hN
  · simp [hN,mass]
  let d := Nat.log 2 N
  have h₂ : (2:ℝ)^d ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  apply (mass_mono (Q:=fun x => ¬On z x) (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le
    (fun _ _ hx => hx)).trans
  apply (h₁ (d+1)).trans
  rw [pow_succ,mul_assoc ((2:ℝ)^d)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (by positivity)) (by positivity)

#print axioms all_bound
end Bounds.Clock
