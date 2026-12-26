import Bounds.LadderNormalStep
import Bounds.LadderNormalDrift

/-!
# One resampling step for the Gaussian comparison
-/

noncomputable section
namespace Bounds.Normal
open Real Finset Variable Plan Filter Clock Resample
open scoped Classical

variable {N R d s : ℕ} {u t H : ℝ}

def carrier (N d : ℕ) (t : ℝ) := phase t (rate*log N) * (damp (baseline N d) t:ℂ)

theorem carrier_bound (sz : Size N d) (t : ℝ) : ‖carrier N d t‖ ≤ 1 := by
  rw [carrier,norm_mul,modulus,one_mul]
  exact damp_unit (base_pos sz) _

theorem identity (N d : ℕ) (t : ℝ) :
    carrier N d t * (exp (-((t*r)^2)*d):ℂ) = model (log N) t := by
  rw [carrier,model,mul_assoc,←Complex.ofReal_mul]
  have h := lam_pos
  unfold damp baseline V
  rw [←exp_add]
  congr 3
  field_simp
  ring

theorem damp_dist {L M : ℝ} (h : 0≤L) (h' : 0≤M) (t : ℝ) :
    ‖(damp L t:ℂ)-damp M t‖ ≤ V*t^2 * |L-M| := by
  have hp := mul_nonneg V_pos.le (sq_nonneg t)
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  apply (exp_dist (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) h)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) h')).trans
  rw [←mul_sub,abs_mul,abs_neg,abs_of_nonneg hp]

theorem local_error (sz : Size N d) (hs : s ∈ times d)
    (hg : 2*(d:ℝ)^3 ≤ 2^d) (ht : |t|≤1) :
    ‖phase t (s+d)*model (log (nextN N d s)) t -
      carrier N d t * phase (t*r) (s-2*d)‖ ≤
      60/(d:ℝ)^3 + V*t^2 * |log (nextN N d s)-baseline N d| := by
  let M := nextN N d s
  have h₁ : phase t (rate*log N+adjust d s) =
      phase t (rate*log N)*phase (t*r) (s-2*d) := by
    rw [phase_add]
    congr 1
    unfold phase adjust r
    rw [mul_assoc]
  have h₂ := phase_dist t ((s:ℝ)+d+rate*log M) (rate*log N+adjust d s)
  have h₃ : ‖phase t ((s:ℝ)+d+rate*log M)-phase t (rate*log N+adjust d s)‖ ≤
      60/(d:ℝ)^3 := by
    apply h₂.trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤2))
      (one_step sz hs hg) (abs_nonneg _) (by norm_num)).trans
    exact le_of_eq (by ring)
  have hh : carrier N d t * phase (t*r) (s-2*d) =
      phase t (rate*log N+adjust d s)*(damp (baseline N d) t:ℂ) := by
    rw [h₁,carrier]
    ring
  rw [hh,model,←mul_assoc,←phase_add]
  rw [←dist_eq_norm]
  apply (dist_triangle _ (phase t (rate*log N+adjust d s)*(damp (log M) t:ℂ)) _).trans
  apply add_le_add
  · rw [dist_eq_norm,←sub_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (damp_unit (Density.log_nat_nonneg M) _)).trans h₃
  rw [dist_eq_norm,←mul_sub,norm_mul,modulus,one_mul]
  exact damp_dist (Density.log_nat_nonneg M) (base_pos sz) _

def average (d : ℕ) (f : ℕ → ℂ) :=
  ∑ s ∈ times d, (prob d s:ℂ)*f s

theorem average_bound {f g : ℕ → ℂ} {h : ℕ → ℝ}
    (h₀ : 0≤H) (ha : ∀ s ∈ times d, ‖f s-g s‖ ≤ H+h s) :
    ‖average d f-average d g‖ ≤ H + ∑ s ∈ times d, prob d s*h s := by
  rw [average,average,←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply le_trans (b:=∑ s ∈ times d, prob d s*(H+h s))
  · apply sum_le_sum
    intro s hs
    rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (prob_nn ..)]
    exact mul_le_mul_of_nonneg_left (ha s hs) (prob_nn ..)
  simp only [mul_add,sum_add_distrib,←sum_mul]
  exact add_le_add_left (mul_le_of_le_one_left h₀ (total_le d)) _

def factor (d : ℕ) (w : ℝ) :=
  average d (fun s => phase w (s-2*d))

theorem transfer (sz : Size N d) (hg : 2*(d:ℝ)^3 ≤ 2^d) (ht : |t|≤1)
    (h₀ : 0≤H)
    (hv : ∀ s ∈ times d,
      ‖odd (nextN N d s) R t-model (log (nextN N d s)) t‖ ≤ H)
    (hm : ∑ s ∈ times d, prob d s * |log (nextN N d s)-baseline N d| ≤ u*d) :
    ‖transform N R d t-carrier N d t*factor d (t*r)‖ ≤
      H+60/(d:ℝ)^3+V*t^2*(u*d) := by
  let h := fun s : ℕ => V*t^2 * |log (nextN N d s)-baseline N d|
  let f := fun s : ℕ => phase t (s+d)*odd (nextN N d s) R t
  let g := fun s : ℕ => carrier N d t * phase (t*r) (s-2*d)
  have hh : average d g = carrier N d t*factor d (t*r) := by
    rw [factor,average,average,mul_sum]
    exact sum_congr rfl fun s _ => mul_left_comm ..
  have h₁ : ∑ s ∈ times d, prob d s*h s ≤ V*t^2*(u*d) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hm (mul_nonneg V_pos.le (sq_nonneg t)))
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun s _ => mul_left_comm ..)
  rw [←hh]
  refine le_trans (average_bound (d:=d) (f:=f) (g:=g) (h:=h)
    (H:=H+60/(d:ℝ)^3) (by positivity) ?_) (add_le_add_right h₁ _)
  intro s hs
  rw [←dist_eq_norm,add_assoc]
  apply (dist_triangle _ (phase t (s+d)*model (log (nextN N d s)) t) _).trans
  apply add_le_add _ (local_error sz hs hg ht)
  unfold f
  rw [dist_eq_norm,←mul_sub,norm_mul,modulus,one_mul]
  exact hv s hs

end Bounds.Normal
