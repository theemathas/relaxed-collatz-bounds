import Bounds.CouplingLayer

/-! Total variation on the entire family. Summation of qᵃ(1−q)
over the initial exponents costs at most one. -/
noncomputable section
namespace Bounds.Coupling
open Density Real Finset

variable {q w K : ℝ}

theorem average_add (b : ℕ) (f g : ℕ → ℝ) :
    avg b (fun x => f x+g x) = avg b f + avg b g := by
  simp only [avg,sum_add_distrib,add_div]

theorem average_sum (n b : ℕ) (f : ℕ → ℕ → ℝ) :
    avg b (fun x => ∑ i ∈ range n, f i x) = ∑ i ∈ range n, avg b (f i) := by
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv,sum_mul]

theorem layer_bound (hw : 0 ≤ w) (hq : 0 ≤ q) (hp : Local q K) (a b : ℕ) :
    avg b (layer w q b a) ≤ (q^a*(1-q))*(half q^b*K*202) := by
  unfold layer
  rw [average_add,average_sum 201 b (edge w q b a 0)]
  have h := sum_le_sum (s:=range 201) (fun j hj =>
    edge_bound hw hq hp a b (d:=0) (by decide) (mem_range.mp hj))
  rw [sum_const,card_range,nsmul_eq_mul] at h
  push_cast at h
  linarith only [h,edge_bound hw hq hp a b (d:=1) (j:=0) le_rfl (by decide)]

theorem total (hw : 0 ≤ w) (hq : 0 ≤ q) (hk : 1 ≤ K) (hp : Local q K) (b : ℕ) :
    avg b (fun x => tile w q b 0 0 x+∑ i ∈ range (b+1), layer w q b i x) ≤
      (1+202*K)*half q^b := by
  rw [average_add,average_sum _ b (layer w q b),tile_start w hq,pow_zero,one_mul]
  have h := sum_le_sum (s:=range (b+1)) (fun i _ => layer_bound hw hq hp i b)
  rw [← sum_mul,← sum_mul,geom_sum_mul_neg] at h
  have := half_pos hq
  have : 0 < K := by linarith
  linarith only [h,show 0 ≤ q^(b+1)*(half q^b*K*202) by positivity]

end Bounds.Coupling
