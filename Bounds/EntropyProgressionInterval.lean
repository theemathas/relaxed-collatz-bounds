import Bounds.EntropyProgressionCount

/-! A thin set on the progression misses many points in every
sufficiently long interval. For any δ below the progression exponent
1−θ, a length N^(1−σ) suffices for some σ > 0. -/

noncomputable section
namespace Bounds.Progression
open Real Finset Filter Density
open scoped Classical

variable {θ δ d ε : ℝ} {M N : ℕ} {P : ℕ → Prop}

private lemma log_scale (ht : 0 < θ) (ht' : θ < 1) (hN : 0 < N)
    (h : 2*N ≤ 2^(width θ M+M)) :
    log N ≤ (θ/(1-θ)+1)*log 2*M := by
  have h' := log_le_log (by positivity : (0:ℝ) < 2*N)
    (by exact_mod_cast h : (2:ℝ)*N ≤ 2^(width θ M+M))
  rw [log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_add] at h'
  have hw : (width θ M:ℝ) < θ/(1-θ)*M+1 :=
    Nat.ceil_lt_add_one (mul_nonneg (div_pos ht (sub_pos.mpr ht')).le (Nat.cast_nonneg _))
  have hl := mul_lt_mul_of_pos_right hw (log_pos (by norm_num : (1:ℝ)<2))
  linarith only [hl,h']

private lemma slot_budget (ht : 0 < θ) (ht' : θ < 1) (hd : 0 < d)
    (hδ : 0 < δ) (hδ' : δ < 1-θ) (D : ℕ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ M : ℕ in atTop, ∀ N : ℕ, 0 < N →
      2*N ≤ 2^(width θ M+M) → 2^(width θ M+M) ≤ 2^D*N →
      (2:ℝ)^(width θ M) * (1 + (2:ℝ)^M*exp (-d*M) + (N:ℝ)^δ) ≤ (N:ℝ)^(1-σ) := by
  let A := (θ/(1-θ)+1)*log 2
  have h₀ := log_pos (by norm_num : (1:ℝ)<2)
  have ha : 0 < A := mul_pos (add_pos (div_pos ht (sub_pos.mpr ht')) zero_lt_one) h₀
  have he : A*(1-θ) = log 2 := by
    unfold A
    field_simp [(sub_pos.mpr ht').ne']
    ring
  have h₁ : 0 < log 2 - A*δ := sub_pos.mpr
    ((mul_lt_mul_of_pos_left hδ' ha).trans_eq he)
  let u := min d (log 2-A*δ)/2
  have hu : 0 < u := by unfold u; positivity
  have hud : 2*u ≤ d := by unfold u; linarith only [min_le_left d (log 2-A*δ)]
  have hua : 2*u ≤ log 2-A*δ := by unfold u; linarith only [min_le_right d (log 2-A*δ)]
  let σ := u/A
  have hσ : 0 < σ := div_pos hu ha
  refine ⟨σ,hσ,?_⟩
  filter_upwards [(tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hu)).eventually
      (eventually_ge_atTop (3*(2:ℝ)^D))] with M hM N hN hlo hhi
  change 3*(2:ℝ)^D ≤ exp (u*M) at hM
  have hl : log N ≤ A*M := log_scale ht ht' hN hlo
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr hN
  let T := (2:ℝ)^M * exp (-(2*u)*M)
  have hs : (N:ℝ)^δ ≤ T := by
    unfold T
    rw [rpow_def_of_pos hp,← show exp (M*log 2) = (2:ℝ)^M from by
      rw [exp_nat_mul,exp_log (by norm_num)],← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hl hδ.le,
      mul_le_mul_of_nonneg_right hua (Nat.cast_nonneg M)]
  have hT : 1 ≤ T :=
    (Real.one_le_rpow (by exact_mod_cast hN : (1:ℝ) ≤ N) hδ.le).trans hs
  have hd' : (2:ℝ)^M*exp (-d*M) ≤ T :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hud) (Nat.cast_nonneg _))) (by positivity)
  calc
    _ ≤ (2:ℝ)^(width θ M)*(3*T) :=
      mul_le_mul_of_nonneg_left (by linarith only [hs,hT,hd']) (by positivity)
    _ = 3*(2:ℝ)^(width θ M+M)*exp (-(2*u)*M) := by unfold T; rw [pow_add]; ring
    _ ≤ 3*((2:ℝ)^D*N)*exp (-(2*u)*M) := by
      have hh : (2:ℝ)^(width θ M+M) ≤ 2^D*N := by exact_mod_cast hhi
      gcongr
    _ = 3*(2:ℝ)^D*N*exp (-(2*u)*M) := by ring
    _ ≤ exp (u*M)*N*exp (-(2*u)*M) := by gcongr
    _ = exp (log N-u*M) := by
      rw [mul_comm (exp _),mul_assoc (N:ℝ),← exp_add,
        show u*M+ -(2*u)*M = -(u*M) by ring,sub_eq_add_neg,exp_add (log N),exp_log hp]
    _ ≤ _ := by
      rw [rpow_def_of_pos hp,exp_le_exp]
      have h' : log N*σ ≤ u*M := calc
        _ ≤ A*M*σ := mul_le_mul_of_nonneg_right hl hσ.le
        _ = _ := by unfold σ; field_simp
      linarith only [h']

/-- Uniform count in polynomially short intervals for a thin family
and a full tail of progression separation estimates. -/
theorem Thin.intervals (h : Thin θ P)
    (hsep : ∀ K : ℕ, ∀ᶠ M : ℕ in atTop, Separate M (K*M))
    (ht : 0 < θ) (ht' : θ < 1) (hδ : 0 < δ) (hδ' : δ < 1-θ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ H : ℕ, (N:ℝ)^(1-σ) ≤ H → H ≤ N →
        (N:ℝ)^δ ≤ (((Ico N (N+H)).filter (fun x => ¬ P x)).card:ℝ) := by
  obtain ⟨d,hd,K,h⟩ := h
  obtain ⟨σ,hσ,hb⟩ := slot_budget ht ht' hd hδ hδ' (⌈θ/(1-θ)⌉₊+2)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hb.and (h.and (hsep K)))
  refine ⟨σ,hσ,?_⟩
  filter_upwards [comparable_scale ht ht' T,eventually_gt_atTop 0]
    with N hs hN H hH hHN
  obtain ⟨M,hM,hlo,hhi⟩ := hs
  obtain ⟨hb,h,hs⟩ := hT M hM
  have hh := ((hb N hN hlo hhi).trans hH).trans
    (count_slots (N:=N) (H:=H) (B:=width θ M) (M:=M) (by omega) P)
  have hc := le_of_mul_le_mul_left hh (by positivity)
  linarith only [hc,h hs]

end Bounds.Progression
