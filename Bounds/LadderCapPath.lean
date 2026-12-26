import Bounds.LadderCapLift

/-!
# Paying for the ordinary continuation and a terminal path
-/

noncomputable section
namespace Bounds.Cap
open Variable Density Real Finset
open scoped Classical

variable {M N b i z x u f y t : ℕ} {L V S E A D : ℝ}

theorem time (hM : 0 < M) (hL : 1 ≤ L)
    (hm : log M + b*log 2 ≤ L+1) (hd : 0 ≤ D) (hi : (i:ℝ) ≤ b/2-D)
    (hv : 0 ≤ V)
    (ht : (t:ℝ) ≤ benchmark*log (3^i*M:ℕ)+10^14*√(V*log (3^i*M:ℕ))) :
    (i:ℝ)+b+t ≤ rate*L+30+10^14*√(V*(2*L))-D := by
  have h : log (3^i*M:ℕ)+β*b ≤ L+1 := by
    push_cast
    rw [log_mul (by positivity) (by positivity),log_pow]
    have hh : (i:ℝ) ≤ b/2 := by linarith only [hi,hd]
    unfold β
    linarith only [hm,mul_le_mul_of_nonneg_right hh (log_nonneg (by norm_num : (1:ℝ) ≤ 3))]
  have h' : log (3^i*M:ℕ) ≤ 2*L := by
    linarith only [h,hL,mul_nonneg beta_pos.le (Nat.cast_nonneg (α:=ℝ) b)]
  change (t:ℝ) ≤ rate*log (3^i*M:ℕ)+10^14*√(V*log (3^i*M:ℕ)) at ht
  linarith only [ht,hi,sqrt_le_sqrt (mul_le_mul_of_nonneg_left h' hv),
    mul_le_mul_of_nonneg_left h rate_pos.le,rate_le,congrArg (·*(b:ℝ)) rate_eq]

def Bulk (L V : ℝ) (x : ℕ) := 0 < x ∧ L ≤ log x + V

theorem finish (fin : Terminal A)
    (hx : Bulk L V x)
    (hz : 1 ≤ (z:ℝ))
    (p : Trace x i b y f) (hf : f ≤ u) (he : (u:ℝ)+A*z^2 ≤ E)
    (ht : (i:ℝ)+b+t ≤ rate*L+30+10^14*√(V*(2*L))-D)
    (hy : Prefix.ordinary^[t] y ≤ 2^z)
    (had : 30+30*V+10^14*√(V*(2*L))+A*z^2+S ≤ D)
    (hv : 0 ≤ V) :
    Success E S x := by
  obtain ⟨a',b',q,ht'⟩ := Resample.ordinary_trace y t
  have hpos := (p.append q).pos hx.1
  have hl := log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le (α:=ℝ) |>.mpr hy)
  push_cast at hl
  rw [log_pow] at hl
  have hl' : log (Prefix.ordinary^[t] y) ≤ 30000*(z:ℝ) := by
    linarith only [hl,hz,mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg z)]
  obtain ⟨c,g,e,r,hr⟩ := fin z hz _ hpos hl'
  refine ⟨_,_,_,(p.append q).append r,?_,?_⟩
  · push_cast
    linarith only [hr,he,(Nat.cast_le (α:=ℝ)).mpr hf,(Nat.cast_le (α:=ℝ)).mpr r.exceptions,
      Nat.cast_nonneg (α:=ℝ) g]
  · push_cast
    have h' : (a':ℝ)+b'=t := by exact_mod_cast ht'
    linarith only [h',ht,hr,had,mul_le_mul_of_nonneg_left hx.2 rate_pos.le,
      mul_le_mul_of_nonneg_right rate_le hv]

theorem bulk_mass (hN : 0 < N) (hl : L = log N) (hm : V ≤ L) :
    mass N ((fun x => ¬ Bulk L V x)) ≤ 2*N*exp (-V) := by
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr hN
  have hu : N*exp (-V) = exp (L-V) := by
    rw [hl,sub_eq_add_neg,exp_add,exp_log hn]
  have hh : 1 ≤ N*exp (-V) := by
    rw [hu]
    exact one_le_exp (by linarith only [hm,hl,log_nat_nonneg N])
  have hb (x) (hx : ¬ Bulk L V x) : (x:ℝ) ≤ N*exp (-V) := by
    by_cases hp : 0 < x
    · rw [hu,←log_le_iff_le_exp (Nat.cast_pos.mpr hp)]
      have h : log x+V < L := lt_of_not_ge (fun h => hx ⟨hp,h⟩)
      linarith
    rw [Nat.eq_zero_of_le_zero (not_lt.mp hp),Nat.cast_zero]
    positivity
  have h : mass N ((fun x => ¬ Bulk L V x)) ≤ N*exp (-V)+1 :=
    mass_width (by positivity) (fun _ _ _ hj =>
      (hb _ hj).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  linarith only [h,hh]

end Bounds.Cap
