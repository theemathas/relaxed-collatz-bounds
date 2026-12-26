import Bounds.LadderNormalModel

/-!
# Perturbing the input scale and the score
-/

noncomputable section
namespace Bounds.Normal
open Real Finset Variable Plan Filter
open scoped Classical Topology

variable {N L M R : ℕ} {t C : ℝ}

theorem perturb (f g : ℕ → ℕ) (hn : 0<N)
    (h : (∑ i ∈ range N, |(f i : ℝ)-g i|) ≤ N*C) (t : ℝ) :
    ‖mean f N t - mean g N t‖ ≤ 2*|t| * C := by
  rw [mean,mean,←sub_div,norm_div,Complex.norm_natCast,div_le_iff₀
    (by exact_mod_cast hn : (0:ℝ)<N),←sum_sub_distrib]
  apply le_trans (norm_sum_le ..)
  apply le_trans (sum_le_sum fun i _ => phase_dist t (f i) (g i))
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0≤2*|t|)).trans_eq (by ring)

theorem even_error (hn : 0<N) (R : ℕ) (t : ℝ) :
    ‖mean (fun i => score R (2*i)) N t - mean (score R) N t‖ ≤ 2*|t| := by
  rw [←mul_one (2*|t|)]
  apply perturb _ _ hn
  apply le_trans (b:=∑ _i ∈ range N, (1:ℝ))
  · apply sum_le_sum
    intro i _
    obtain ⟨hh,ha⟩ := Plan.even i R
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hh)),sub_le_iff_le_add]
    exact_mod_cast ha
  simp

theorem model_dist (hm : 0<M) (h : M ≤ N) (h' : N ≤ 3*M) (ht : |t|≤1) :
    ‖model (log M) t-model (log N) t‖ ≤ (120+2*V)*|t| := by
  have hn : 0<N := hm.trans_le h
  have h₁ := log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr h)
  have h₂ := log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr h')
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by positivity) (by positivity)] at h₂
  have h₃ : |log M-log N| ≤ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
    linarith only [h₂,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  obtain ⟨h₄,h₅⟩ := Plan.target hm h h'
  have h₆ : |rate*log M-rate*log N| ≤ 60 := by
    rw [abs_of_nonpos (sub_nonpos.mpr h₄)]
    linarith only [h₅]
  have h₇ : t^2 ≤ |t| := by
    rw [←sq_abs,sq]
    exact mul_le_of_le_one_right (abs_nonneg _) ht
  rw [model,model,←dist_eq_norm,add_mul]
  apply (dist_triangle _ (phase t (rate*log N)*(damp (log M) t:ℂ)) _).trans
  apply add_le_add
  · rw [dist_eq_norm,←sub_mul,norm_mul]
    apply (mul_le_of_le_one_right (norm_nonneg _)
      (damp_unit (Density.log_nat_nonneg M) _)).trans
    apply (phase_dist ..).trans
    linarith only [mul_le_mul_of_nonneg_left h₆ (abs_nonneg t)]
  rw [dist_eq_norm,←mul_sub,norm_mul,modulus,one_mul]
  apply (damp_dist (Density.log_nat_nonneg M) (Density.log_nat_nonneg N) _).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left h₇ V_pos.le) h₃ (abs_nonneg _)
    (mul_nonneg V_pos.le (abs_nonneg _))).trans_eq
  ring

theorem sum_even_odd (f : ℕ → ℂ) (n : ℕ) :
    ∑ i ∈ range (2*n), f i =
      (∑ i ∈ range n, f (2*i)) + ∑ i ∈ range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ _ (2*n+1), sum_range_succ _ (2*n), ih,
        sum_range_succ, sum_range_succ]
    ring

theorem half_aux (hl : M ≤ L) (hu : L ≤ M+1) (R : ℕ) (t : ℝ) :
    (∑ i ∈ range (L+M), phase t (score R i)) =
    (∑ i ∈ range L, phase t (score R (2*i)))+
    ∑ i ∈ range M, phase t (score R (2*i+1)) := by
  rcases eq_or_lt_of_le hl with h|h
  · subst L
    rw [←two_mul,sum_even_odd]
  have he : L=M+1 := by omega
  rw [he,show M+1+M=2*M+1 by omega,sum_range_succ,sum_even_odd,
    sum_range_succ _ M]
  ring

theorem half (hl : M ≤ L) (hu : L ≤ M+1) (hm : 0<M) (R : ℕ) (t : ℝ) (z : ℂ) :
    (↑(L+M:ℕ):ℝ)*‖mean (score R) (L+M) t-z‖ ≤
      L*‖mean (fun i => score R (2*i)) L t-z‖+M*‖odd M R t-z‖ := by
  have he : (↑(L+M:ℕ):ℂ)*(mean (score R) (L+M) t-z) =
      L*(mean (fun i => score R (2*i)) L t-z)+M*(odd M R t-z) := by
    have hp : 0<L := hm.trans_le hl
    rw [mul_sub,mul_sub,mul_sub,odd,mean,mean,mean,
      mul_div_cancel₀ _ (Nat.cast_ne_zero (R:=ℂ) |>.mpr (by omega : L+M ≠ 0)),
      mul_div_cancel₀ _ (Nat.cast_ne_zero (R:=ℂ) |>.mpr hp.ne'),
      mul_div_cancel₀ _ (Nat.cast_ne_zero (R:=ℂ) |>.mpr hm.ne'),half_aux hl hu]
    push_cast
    ring
  simpa only [norm_mul,Complex.norm_natCast] using (congrArg norm he).trans_le
    (norm_add_le ..)

end Bounds.Normal
