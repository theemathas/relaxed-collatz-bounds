import Bounds.LiftTest

/-! Sum over all admissible pairs of clocks. -/
noncomputable section
namespace Bounds.Resample
open Real Finset Tao Prefix
open scoped Classical

theorem triangle {f : ℕ → ℕ → ℝ} (hf : ∀ i j, 0 ≤ f i j)
    {S T : Finset ℕ} {Q : ℕ} (hs : S ⊆ range Q)
    (ht : ∀ s ∈ S, ∀ t ∈ T, s+t < Q) :
    ∑ s ∈ S, ∑ t ∈ T, f s t ≤ ∑ b ∈ range Q, ∑ s ∈ range (b+1), f s (b-s) := by
  have h (b : ℕ) (hb : b ∈ range Q) :
      ∑ s ∈ range (b+1), f s (b-s) =
        ∑ s ∈ range Q, if s ≤ b then f s (b-s) else 0 := by
    rw [←sum_filter]
    have he : (range Q).filter (· ≤ b) = range (b+1) := by
      ext s
      have := mem_range.mp hb
      simp only [mem_filter,mem_range]
      omega
    rw [he]
  rw [sum_congr rfl h,sum_comm (s:=range Q) (t:=range Q)]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ =>
    sum_nonneg fun j _ => by split; exact hf ..; exact le_rfl))
  refine sum_le_sum fun s hS => ?_
  have sub : T.image (s+·) ⊆ range Q := by
    intro b hb
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hb
    exact mem_range.mpr (ht s hS t ht')
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by
    split; exact hf ..; exact le_rfl))
  rw [sum_image (fun a _ b _ he => Nat.add_left_cancel he)]
  simp

def land (N r z : ℕ) (D : ℝ) (b y : ℕ) : Prop :=
  ∃ k : ℕ, log N / 10 ≤ ((b+r+k:ℕ):ℝ) ∧ ((b+r+k:ℕ):ℝ) ≤ D * log N ∧
    ordinary^[k] y ≤ 2^z

theorem land_hit {N r z b x : ℕ} {D : ℝ}
    (h : land N r z D b (ordinary^[b+r] (2*x+1))) : hit D N z x := by
  obtain ⟨k,h₁,h₂,h₃⟩ := h
  exact ⟨_,h₁,h₂,by rw [add_comm (b+r),Function.iterate_add_apply];exact h₃⟩

theorem fit_span {j b N : ℕ} (hj : j < span N b) :
    2^b*(j+2) ≤ N := by
  unfold span at hj
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < 2^b)).mp (by omega)

theorem hit_mass (C : ℝ) (z N : ℕ) :
    Density.mass N (hit C N z) + Density.mass N (fun x => ¬hit C N z x) = N := by
  rw [Density.mass_eq,Density.mass_eq,←sum_add_distrib]
  trans ∑ _ ∈ range N, (1:ℝ)
  · exact sum_congr rfl fun x _ => by by_cases h : hit C N z x <;> simp [h]
  simp

def credit (N d m z : ℕ) (D : ℝ) (T : Finset ℕ) (s : ℕ) :=
  ∑ t ∈ T, partMass N d m s (land N (d+m) z D) t

theorem lift_upper {N d m z A Q : ℕ} {C D : ℝ} {S T : Finset ℕ}
    (hm : Mix A C) (hN : 0 < N) (hd : 1 ≤ d) (hl : 9*d ≤ m)
    (hs : S ⊆ range Q) (ht : ∀ s ∈ S, ∀ t ∈ T, s+t < Q) :
    (∑ s ∈ S, prob d s * credit N d m z D T s) ≤
    1 - fail D z N + Q*(C/(m:ℝ)^A) := by
  let P := land N (d+m) z D
  have h := count (N:=N) (r:=d+m) (c:=0) (J:=span N) (S:=range Q)
    (P:=P) (Q:=hit D N z) (by omega)
    (fun b _ j hj => by simpa using fit_span hj)
    (fun _ _ _ => land_hit)
  simp only [credit,mul_sum]
  apply le_trans (triangle (f:=fun s t => prob d s * partMass N d m s P t)
    (fun i j => mul_nonneg (prob_nn ..) (partMass_nn ..)) hs ht)
  apply le_trans (sum_le_sum fun b _ => per_clock hm hN hd hl b P)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  apply add_le_add_left
  simp only [div_eq_mul_inv,←sum_mul,fail]
  have hp : 0 < (N:ℝ) := by positivity
  rw [←div_eq_mul_inv,←div_eq_mul_inv,le_sub_iff_add_le,←add_div,div_le_one hp]
  exact (add_le_add_left h _).trans_eq (hit_mass D z N)

end Bounds.Resample
