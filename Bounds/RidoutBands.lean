import Bounds.RidoutTensor
import Bounds.RidoutUpper
import Bounds.RidoutWeights
import Bounds.LadderSeparate

/-! Separation on unbounded sets of scales with a common multiplicative
window. The nonzero Euler moment and the box of coefficients are
both fixed before choosing a threshold. -/
noncomputable section
namespace Bounds.Ridout
open Finset Real Filter
open scoped Classical

variable {r s n C W : ℕ} {d M : Fin n → ℕ} {L ε : ℝ}

private theorem uniform_setup (n : ℕ) (he : 0 < ε) (hn : 10 ≤ ε^2*n) :
    ∃ d : Fin n → ℕ, (∀ i, 0 < d i) ∧ ∃ S : Finset ℚ, ∃ K : ℝ, 0 < K ∧
      ∀ (x : Fin n → ℚ) (A B g : Fin n → ℝ) (L : ℝ),
      (∀ i, x i ∉ S) → (∀ i, A i ∈ Set.Icc 0 1) → (∀ i, B i ∈ Set.Icc 0 1) →
      (∀ i, g i ∈ Set.Icc 0 1) → 0 < L → (∀ i, |(x i:ℝ)-1| ≤ exp (-(L*g i/d i))) →
      ∃ (c : Box d → ℤ) (j : Fin n → ℕ), c ≠ 0 ∧
        (∀ v, c v ≠ 0 →
          |∑ i, (((v i).val:ℝ)/d i - 1/2)*A i| ≤ ε*n ∧
          |∑ i, (((v i).val:ℝ)/d i - 1/2)*B i| ≤ ε*n) ∧
        valAt c j x ≠ 0 ∧ |(valAt c j x:ℝ)| ≤
          K * exp (L*(2*ε*n - (∑ i, g i)/2)) := by
  obtain ⟨d,hd,hd'⟩ := detect n he
  obtain ⟨N,hN⟩ := box hd he hn
  obtain ⟨S,hS⟩ := hd' N
  obtain ⟨K,hK,hU⟩ := upper hd he N
  refine ⟨d,hd,S,K,hK,?_⟩
  intro x A B g L hx hA hB hg hl herr
  obtain ⟨c,hc,hc',hw,hm⟩ := hN A B g hA hB hg
  obtain ⟨j,hj,h⟩ := hS x hx c hc hc'
  exact ⟨c,j,hc,hw,h,hU g L x c j hg hl herr hc' hj (hm j)⟩

private def weight (d : Fin n → ℕ) (L : ℝ) (f : Fin n → ℝ) (i : Fin n) :=
  d i * f i / L

private theorem weight_range {f : Fin n → ℝ} (hl : 0 < L)
    (hm : ∀ i, (2*C+1:ℝ)*(d i*M i:ℝ) ≤ L)
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ (2*C+1:ℝ)*M i) (i) :
    weight d L f i ∈ Set.Icc 0 1 := by
  have hp := (h i).1
  refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) hl.le,(div_le_iff₀ hl).mpr ?_⟩
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_left (h i).2 (Nat.cast_nonneg (d i))).trans
    (by rw [mul_left_comm]; exact hm i)

private theorem obstruction (hr : 0 < r) (hs : 0 < s) (C : ℕ) (n : ℕ)
    (he : 0 < ε) (hn : 10 ≤ ε^2*n) :
    ∃ d : Fin n → ℕ, (∀ i, 0 < d i) ∧ ∃ T : ℕ, ∃ K : ℝ,
      ∀ (M : Fin n → ℕ) (L : ℝ), 0 < L →
      (∀ i, T ≤ M i) → (∀ i, (2*C+1:ℝ)*(d i*M i:ℝ) ≤ L) →
      (∀ i, ¬Gap r s C (M i)) → (∑ i, (d i:ℝ)*M i) ≤ K + 8*L*ε*n := by
  obtain ⟨d,hd,S,K,hk,hu⟩ := uniform_setup n he hn
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and (Point.avoid hr hs C S))
  refine ⟨d,hd,T,2*log K,?_⟩
  intro M L hl ht hm hgap
  let p := fun i => Classical.choice (point (hgap i))
  let A := weight d L (fun i => (p i).A)
  let B := weight d L (fun i => (p i).B)
  let g := weight d L (fun i => (p i).loss)
  have ha (i) : L*A i = d i * (p i).A := mul_div_cancel₀ _ hl.ne'
  have hb (i) : L*B i = d i * (p i).B := mul_div_cancel₀ _ hl.ne'
  have hg (i) : L*g i = d i * (p i).loss := mul_div_cancel₀ _ hl.ne'
  have h₁ (i) := (hT (M i) (ht i)).1
  have H (i) := (p i).bounds hr hs (h₁ i)
  have he' (i) : |((p i).x:ℝ)-1| ≤ exp (-(L*g i/d i)) := by
    rw [hg,mul_div_cancel_left₀ _ (by exact_mod_cast (hd i).ne')]
    exact (p i).error hr hs
  have h₀ (i) : 0 ≤ (p i).loss := le_trans
    (sub_nonneg.mpr (by exact_mod_cast h₁ i)) (H i).2.2.1
  obtain ⟨c,j,hc,hw,h₃,h₄⟩ := hu (fun i => (p i).x) A B g L
    (fun i => (hT _ (ht i)).2 (p i)) (weight_range hl hm (fun i => (H i).1))
    (weight_range hl hm (fun i => (H i).2.1))
    (weight_range hl hm (fun i => ⟨h₀ i,(H i).2.2.2⟩)) hl he'
  exact tie hd hl hr hs p ha hb hg hk hc hw h₃ h₄

private theorem clear_band (hr : 0 < r) (hs : 0 < s) (C : ℕ) (hW : 0 < W) :
    ∃ n : ℕ, ∃ d : Fin n → ℕ, (∀ i, 0 < d i) ∧
      ∀ᶠ N : ℕ in atTop, ∃ i, ∀ m : ℕ, N ≤ d i*m → d i*m ≤ W*N → Gap r s C m := by
  let P := (2*C+1:ℝ)*W
  let ε := 1/(16*P)
  have hp : 0 < P := by unfold P; positivity
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (10/ε^2)
  have hn' : 10 ≤ ε^2*n := ((div_lt_iff₀' (by positivity)).mp hn).le
  have hn0 : (1:ℝ) ≤ n := by
    have h : (0:ℝ) < n := lt_trans (by positivity) hn
    exact_mod_cast Nat.cast_pos.mp h
  obtain ⟨d,hd,T,K,h⟩ := obstruction hr hs C n he hn'
  let U := ∑ i, d i
  refine ⟨n,d,hd,?_⟩
  filter_upwards [eventually_ge_atTop (U*T),eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*K))]
    with N hT hnz hN
  change 2*K < (N:ℝ) at hN
  have hpos : 0 < N := hnz
  by_contra! hnz'
  choose M hlo hhi hbad using hnz'
  have ht (i) : T ≤ M i := by
    apply Nat.le_of_mul_le_mul_left _ (hd i)
    have h₁ : d i ≤ U := single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact (Nat.mul_le_mul_right _ h₁).trans (hT.trans (hlo i))
  have hm (i) : (2*C+1:ℝ)*(d i*M i:ℝ) ≤ P*N := by
    unfold P
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hhi i) (by positivity)
  have he₁ := h M (P*N) (by positivity) ht hm hbad
  have hs₁ : (n:ℝ)*N ≤ ∑ i, (d i:ℝ)*M i := calc
    _ = ∑ _ : Fin n, (N:ℝ) := by simp
    _ ≤ _ := sum_le_sum fun i _ => by exact_mod_cast hlo i
  have hsmall : 8*(P*N)*ε*n = (n:ℝ)*N/2 := by unfold ε; field_simp; ring
  linarith only [he₁,hs₁,hsmall,hN,
    le_mul_of_one_le_left (Nat.cast_nonneg N) hn0]

/-- For each fixed width, every sufficiently large scale is within
a bounded factor of a window on which the separation test holds
simultaneously. Both bases can be arbitrary positive integers. -/
theorem intervals (hr : 0 < r) (hs : 0 < s) (C : ℕ) (hW : 0 < W) :
    ∃ D : ℕ, ∀ᶠ N : ℕ in atTop, ∃ M : ℕ, N ≤ M ∧ M ≤ D*N ∧
      ∀ m : ℕ, M ≤ m → m ≤ W*M → Gap r s C m := by
  obtain ⟨n,d,hd,h⟩ := clear_band hr hs C hW
  let D := ∏ i, d i
  have hp : 0 < D := prod_pos fun i _ => hd i
  refine ⟨D,?_⟩
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop T] with N hN
  obtain ⟨i,hi⟩ := hT (D*N) (hN.trans (Nat.le_mul_of_pos_left _ hp))
  obtain ⟨v,hv⟩ : d i ∣ D := dvd_prod_of_mem _ (mem_univ i)
  have hv' : 0 < v := Nat.pos_of_mul_pos_left (hv ▸ hp)
  refine ⟨v*N,Nat.le_mul_of_pos_left _ hv',?_,?_⟩
  · exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left v (hd i)).trans_eq hv.symm)
  intro m hm hm'
  apply hi
  · rw [hv,mul_assoc]
    exact Nat.mul_le_mul_left _ hm
  rw [hv,mul_assoc (d i),mul_left_comm W]
  exact Nat.mul_le_mul_left _ hm'

theorem gap_often (hr : 0 < r) (hs : 0 < s) (C : ℕ) :
    ∃ᶠ M : ℕ in atTop, Gap r s C M := by
  obtain ⟨D,h⟩ := intervals hr hs C (show 0 < 1 by decide)
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨_,h₀,M,hM,_,hg⟩ := ((eventually_ge_atTop N).and h).exists
  exact ⟨M,h₀.trans hM,hg M le_rfl (by simp)⟩

theorem separate_often (C : ℕ) :
    ∃ᶠ M : ℕ in atTop, Progression.Separate M (C*M) :=
  separate_of_gap (fun c => gap_often (by decide) (by decide) c) C

end Bounds.Ridout
