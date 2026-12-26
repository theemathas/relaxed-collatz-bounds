import Bounds.TradeGeometric

/-! Uniform summability of reciprocal visits, with a tail that is
exponentially small in the bit length of the cutoff. -/

noncomputable section
namespace Bounds.Trade
open Density Real Finset
open scoped Classical

variable {x a b y e K h : ℕ} {d : Record}

def weight (d : Record) (i : ℕ) := (d.val i : ℝ)⁻¹

def total (K : ℕ) := constant K / (1-decay)

theorem total_pos (K : ℕ) : 0 < total K :=
  div_pos (constant_pos K) (sub_pos.mpr decay_lt)

theorem total_id (K h : ℕ) :
    constant K*decay^h + total K*decay^(h+1) = total K*decay^h := by
  have hz : 0 < 1-decay := sub_pos.mpr decay_lt
  rw [pow_succ]
  unfold total
  field_simp
  ring

theorem Route.octave (r : Route d x a b y e) (hx : 0 < x) (opt : Efficient x a b y e)
    (hk : LocalBudget K) (h : ℕ) {s : Finset ℕ} (hs : s ⊆ visits d (a+b) h) :
    ∑ i ∈ s, weight d i ≤ constant K * decay^h := by
  have hc : (s.card : ℝ) ≤ constant K * decay^h * 2^h :=
    (Nat.cast_le.mpr (card_le_card hs)).trans ((r.count hx opt hk h).trans (major_le K h))
  calc
    _ ≤ ∑ _ ∈ s, ((2:ℝ)^h)⁻¹ := by
      apply sum_le_sum
      intro i hi
      unfold weight
      simp only [← one_div]
      exact one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^h)
        (show (2:ℝ)^h ≤ d.val i by exact_mod_cast (mem_visits.mp (hs hi)).2.1)
    _ = s.card / (2:ℝ)^h := by rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr hc

theorem Route.bound (r : Route d x a b y e) (hx : 0 < x) (opt : Efficient x a b y e)
    (hk : LocalBudget K) (l : ℕ) {s : Finset ℕ} (hs : s ⊆ range (a+b))
    (hlo : ∀ i ∈ s, 2^h ≤ d.val i) (hhi : ∀ i ∈ s, d.val i < 2^(h+l)) :
    ∑ i ∈ s, weight d i ≤ total K * decay^h := by
  induction l generalizing h s with
  | zero =>
    have hem : s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact (hhi i hi).not_ge (hlo i hi)
    rw [hem,sum_empty]
    exact mul_nonneg (total_pos _).le (pow_nonneg decay_pos.le _)
  | succ l ih =>
    rw [← sum_filter_add_sum_filter_not s (fun i => d.val i < 2^(h+1)),← total_id]
    apply add_le_add
    · apply r.octave hx opt hk
      intro i hi
      obtain ⟨hi,hlt⟩ := mem_filter.mp hi
      exact mem_visits.mpr ⟨mem_range.mp (hs hi),hlo i hi,hlt⟩
    apply ih ((filter_subset ..).trans hs)
    · exact fun i hi => le_of_not_gt (mem_filter.mp hi).2
    intro i hi
    rw [show h+1+l=h+l.succ by omega]
    exact hhi i (mem_filter.mp hi).1

theorem Route.reciprocal (r : Route d x a b y e) (hx : 0 < x)
    (opt : Efficient x a b y e) (hk : LocalBudget K)
    {s : Finset ℕ} (hs : s ⊆ range (a+b)) (hlo : ∀ i ∈ s, 2^h ≤ d.val i) :
    ∑ i ∈ s, weight d i ≤ total K * decay^h := by
  apply r.bound hx opt hk (s.sup d.val) hs hlo
  exact fun i hi => lt_of_le_of_lt
    ((Finset.le_sup (f:=d.val) hi).trans (Nat.le_add_left _ h)) Nat.lt_two_pow_self

/-- This applies to all representations of all efficient counts.
No bound on the number of exceptions is part of the hypotheses. -/
theorem reciprocal :
    ∃ C : ℝ, 0 < C ∧ ∀ {x a b y e d}, 0 < x → Route d x a b y e → Efficient x a b y e →
      ∀ H : ℕ, ∑ i ∈ (range (a+b)).filter (fun i => 2^H ≤ d.val i),
        (d.val i : ℝ)⁻¹ ≤ C * exp (-(H:ℝ)/100) := by
  obtain ⟨K,hk⟩ := local_budget
  refine ⟨total K,total_pos _,?_⟩
  intro x a b y e d hx r opt H
  rw [show -(H:ℝ)/100=H*(-(1/100)) by ring,exp_nat_mul]
  exact r.reciprocal hx opt hk (filter_subset ..) (fun i hi => (mem_filter.mp hi).2)

end Bounds.Trade
