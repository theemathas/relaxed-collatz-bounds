import Bounds.EntropyProgressionInterval

/-! The simultaneous lower bound at every exception budget holds
on many inputs in each sufficiently long interval. -/

noncomputable section
namespace Bounds.Progression
open Real Finset Filter Density
open scoped Classical

variable {δ ε : ℝ}

/-- Every δ in (0,1) with δ·extra < ε is an admissible exponent.
The witnesses work for all paths, including all exception counts. -/
theorem frontier_intervals
    (hsep : ∀ K : ℕ, ∀ᶠ M : ℕ in atTop, Separate M (K*M))
    (hδ : 0 < δ) (hδ' : δ < 1) (he : δ*extra < ε) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ H : ℕ, (N:ℝ)^(1-σ) ≤ H → H ≤ N →
        (N:ℝ)^δ ≤ (((Ico N (N+H)).filter (fun x =>
          ∀ a b e, Trace x a b 1 e →
            (Budget.curve (e/log x) + extra - ε)*log x ≤ (a:ℝ)+b)).card:ℝ) := by
  have hd := (lt_div_iff₀ extra_pos).mpr he
  obtain ⟨θ,hθ,ht⟩ := exists_between (max_lt (sub_pos.mpr hδ')
    (show 1-ε/extra < 1-δ by linarith only [hd]))
  obtain ⟨ht₀,ht₁⟩ := max_lt_iff.mp hθ
  have ht' : θ < 1 := by linarith only [ht,hδ]
  have hh := (lt_div_iff₀ extra_pos).mp
    (show 1-θ < ε/extra by linarith only [ht₁])
  let η := ε-(1-θ)*extra
  have hη : 0 < η := sub_pos.mpr hh
  obtain ⟨σ,hσ,h⟩ := (all_prices ht₀ ht' hη).intervals hsep ht₀ ht' hδ
    (by linarith only [ht])
  refine ⟨σ,hσ,?_⟩
  filter_upwards [h] with N hN H hH hH'
  refine (hN H hH hH').trans (Nat.cast_le.mpr (card_le_card ?_))
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,fun a b e t => le_of_not_gt fun hlt =>
    hx' ⟨a,b,e,t,?_⟩⟩
  convert hlt using 1
  unfold η
  ring

theorem frontier_dyadic
    (hsep : ∀ K : ℕ, ∀ᶠ M : ℕ in atTop, Separate M (K*M))
    (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
      (N:ℝ)^δ ≤ (((Ico N (2*N)).filter (fun x =>
        ∀ a b e, Trace x a b 1 e →
          (Budget.curve (e/log x) + extra - ε)*log x ≤ (a:ℝ)+b)).card:ℝ) := by
  obtain ⟨δ,hδ,h⟩ := exists_between (lt_min zero_lt_one (div_pos he extra_pos))
  obtain ⟨hδ',hh⟩ := lt_min_iff.mp h
  obtain ⟨σ,hσ,h⟩ := frontier_intervals hsep hδ hδ' ((lt_div_iff₀ extra_pos).mp hh)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with N hN h₁
  have hle : (N:ℝ)^(1-σ) ≤ N := by
    refine (rpow_le_rpow_of_exponent_le (by exact_mod_cast h₁)
      (show 1-σ ≤ 1 by linarith only [hσ])).trans_eq (rpow_one _)
  rw [two_mul]
  exact hN N hle le_rfl

end Bounds.Progression
