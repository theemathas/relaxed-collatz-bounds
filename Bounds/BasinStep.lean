import Bounds.LiftLaw
import Bounds.LadderTaoJoint

/-!
# Resampling invariant predicates at a freely chosen horizon

On the first N odd inputs, a set invariant under the ordinary map can
be tested before or after a complete Syracuse word. Retaining the
clock yields a lower bound by a mixture of densities at smaller N.
-/

noncomputable section
namespace Bounds.Basin
open Finset Filter Real Prefix Resample
open scoped Classical

def Stable (P : ℕ → Prop) := ∀ x, P (ordinary x) ↔ P x

def freq (P : ℕ → Prop) (N : ℕ) : ℝ := Density.mass N (fun i => P (2*i+1)) / N

variable {P : ℕ → Prop} {N d s m : ℕ}

theorem Stable.compl (hp : Stable P) : Stable (fun x => ¬P x) := fun x => not_congr (hp x)

theorem Stable.iter (hp : Stable P) (t x : ℕ) : P (ordinary^[t] x) ↔ P x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',hp _,ih]

theorem freq_nn (P : ℕ → Prop) (N : ℕ) : 0 ≤ freq P N :=
  div_nonneg (Density.mass_nonneg ..) (by positivity)

theorem freq_le (P : ℕ → Prop) (N : ℕ) : freq P N ≤ 1 := by
  by_cases h : N = 0
  · simp [freq,h]
  exact (div_le_one (by positivity : (0:ℝ)<N)).mpr (Density.mass_le ..)

theorem mass_compl (P : ℕ → Prop) (N : ℕ) :
    Density.mass N P + Density.mass N (fun i => ¬ P i) = N := by
  rw [Density.mass_eq,Density.mass_eq,←sum_add_distrib]
  trans ∑ _ ∈ range N, (1:ℝ)
  · exact sum_congr rfl fun i _ => by by_cases h : P i <;> simp [h]
  simp

theorem freq_compl (P : ℕ → Prop) (hN : 0 < N) :
    freq P N + freq (fun x => ¬P x) N = 1 := by
  rw [freq,freq,←add_div,mass_compl (fun i => P (2*i+1)),div_self (by positivity)]

private def piece (P : ℕ → Prop) (N d m s : ℕ) :=
  ∑ t ∈ good m (1/10), partMass N d m s (fun _ y => P y) t

private theorem piece_le (hp : Stable P) (hm : 0 < m) (N d s : ℕ) :
    piece P N d m s ≤ freq P (nextN N d s) := by
  let M := nextN N d s
  let Q := fun i => P (2*i+1)
  have h₀ := Resample.count (N:=M) (r:=m) (c:=d) (J:=fun t => span N (s+t))
    (S:=good m (1/10)) (P:=fun _ y => P y) (Q:=Q) hm
    (fun _ _ _ hj => fit_next hj)
    (fun _ _ _ => (hp.iter _ _).mp)
  simp only [piece,partMass,←mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left h₀ (by unfold weight; positivity))
  change weight N d s * Density.mass M Q ≤ Density.mass M Q / M
  by_cases hM : M=0
  · simp [hM,Density.mass]
  rw [le_div_iff₀ (by positivity),mul_right_comm]
  exact mul_le_of_le_one_left (Density.mass_nonneg ..) (weight_le ..)

private theorem piece_ge (hp : Stable P) (hN : 2^(1000*d) ≤ N)
    (hd : 1 ≤ d) (hg : 2*(d:ℝ)^3 ≤ 2^d) (hs : s ∈ good d (1/10))
    (ht : Full (9*d) (1/10) (1/(d:ℝ)^3)) :
    freq P (nextN N d s) ≤ piece P N d (9*d) s + 2/(d:ℝ)^3 := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have he : piece P N d (9*d) s + piece (fun x => ¬P x) N d (9*d) s =
      credit N d (9*d) 0 0 (good (9*d) (1/10)) s +
      lost N d (9*d) 0 0 (good (9*d) (1/10)) s := by
    unfold piece credit lost
    rw [←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    unfold partMass
    rw [←mul_add,←mul_add,stack_total _ (fun _ => P),
      stack_total _ (fun t => land N (d+9*d) 0 0 (s+t))]
  have hm : 0 < nextN N d s := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    change 1 * 2^s ≤ _
    rw [one_mul]
    have := mem_range.mp (mem_filter.mp hs).1
    exact le_trans ((Nat.pow_le_pow_right (by decide : 0<2) (show s ≤ 1000*d by omega)).trans hN)
      (Nat.le_mul_of_pos_left _ (by positivity))
  linarith only [piece_le hp.compl (by omega : 0<9*d) N d s, freq_compl P hm,
    (deficit N d s 0 0 _ hN hd hg hs ht).trans_eq he.symm]

private theorem step {B : ℝ} (hB : Mix 4 B) (hp : Stable P)
    (hN : 2^(1000*d) ≤ N) (hd : 1 ≤ d) (hg : 2*(d:ℝ)^3 ≤ 2^d)
    (ht : Full (9*d) (1/10) (1/(d:ℝ)^3)) :
    (∑ s ∈ good d (1/10), prob d s * freq P (nextN N d s)) ≤
    freq P N + (2+30*B/9^4)/(d:ℝ)^3 := by
  have hs : good d (1/10) ⊆ range (30*d) := (filter_subset _ _).trans (range_mono (by omega))
  have hr : ∀ s ∈ good d (1/10), ∀ t ∈ good (9*d) (1/10), s+t < 30*d := by
    intro s hs t ht
    have := mem_range.mp (mem_filter.mp hs).1
    have := mem_range.mp (mem_filter.mp ht).1
    omega
  have hn : 0<N := lt_of_lt_of_le (by positivity) hN
  have h := Resample.count (N:=N) (r:=d+9*d) (c:=0) (J:=span N) (S:=range (30*d))
    (P:=fun _ => P) (Q:=fun i => P (2*i+1)) (by omega)
    (fun b _ j hj => by simpa using fit_span hj)
    (fun _ _ _ => (hp.iter _ _).mp)
  apply le_trans (sum_le_sum (s:=good d (1/10)) fun s hs =>
    mul_le_mul_of_nonneg_left (piece_ge hp hN hd hg hs ht) (prob_nn d s))
  simp only [mul_add,sum_add_distrib,←sum_mul]
  have hc : ∑ s ∈ good d (1/10), prob d s ≤ 1 := clock_upper ..
  rw [add_div,add_comm (2/_),←add_assoc]
  apply add_le_add _ (mul_le_of_le_one_left (by positivity) hc)
  simp only [piece,mul_sum]
  apply le_trans (triangle (f:=fun s t => prob d s * partMass N d (9*d) s (fun _ => P) t)
    (fun i j => mul_nonneg (prob_nn ..) (partMass_nn ..)) hs hr)
  apply le_trans (sum_le_sum fun b _ => per_clock hB hn hd le_rfl b (fun _ => P))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  simp only [div_eq_mul_inv,←sum_mul]
  simp only [←div_eq_mul_inv]
  apply add_le_add (div_le_div_of_nonneg_right h (by positivity))
  push_cast
  exact le_of_eq (by field_simp)

/-- A lower bound for the whole weighted excess over any common floor.
The constant in the mixing theorem is absorbed into the threshold. -/
theorem eventual_step : ∀ᶠ d : ℕ in atTop, ∀ N : ℕ, 2^(1000*d) ≤ N →
    ∀ P, Stable P → ∀ l : ℝ, l ≤ 1 →
    l + (∑ s ∈ good d (1/10), prob d s * (freq P (nextN N d s) - l)) ≤
    freq P N + 1/(d:ℝ)^2 := by
  obtain ⟨B,hB,h⟩ := Tao.joint 4
  filter_upwards [eventually_ge_atTop 1,large 3,full 3 (by norm_num : (0:ℝ)<1/10),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (3+30*B/9^4))]
    with d hd hg hf hb N hN P hp l hl
  have hu := step h hp hN hd hg hf.2
  have hh : 1 - 1/(d:ℝ)^3 ≤ ∑ s ∈ good d (1/10), prob d s := hf.1
  have hc : ∑ s ∈ good d (1/10), prob d s ≤ 1 := clock_upper ..
  have he : (2+30*B/9^4)/(d:ℝ)^3 + 1/(d:ℝ)^3 ≤ 1/(d:ℝ)^2 := by
    rw [←add_div]
    change 3+30*B/9^4 ≤ (d:ℝ) at hb
    field_simp
    linarith
  simp only [mul_sub,sum_sub_distrib,←sum_mul]
  linarith only [hu,hh,he,mul_le_of_le_one_right (sub_nonneg.mpr hc) hl]

end Bounds.Basin
