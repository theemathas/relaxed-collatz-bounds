import Bounds.RothInduction
import Bounds.LadderRothHeight
import Bounds.RothAuxiliary
import Bounds.RothSeparate

/-! A rational-points index theorem with rapidly decreasing partial
degrees and its two-base consequence at every sufficiently large scale. -/
noncomputable section
namespace Bounds.Roth
open Finset Real Filter Ridout
open scoped Classical

theorem strong (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ K : ℕ, Strong n η K := by
  induction n generalizing η with
  | zero =>
    refine ⟨1,?_⟩
    intro d x c H _ _ _ _ _ hc _
    refine ⟨0,fun i => Fin.elim0 i,?_⟩
    obtain ⟨v,hv⟩ : ∃ v, c v ≠ 0 := by
      by_contra! h
      exact hc (funext h)
    rw [value,sum_eq_single_of_mem v (mem_univ _) (fun a _ h => (h (Subsingleton.elim ..)).elim)]
    simp [mon,hv]
  | succ n ih =>
    let ε := min (η/2) 1
    let δ := ε^2/(8*(n+1:ℝ))
    have he : 0 < ε := lt_min (by positivity) zero_lt_one
    have hd : 0 < δ := by unfold δ; positivity
    have hd' : (n+1:ℝ)*δ < ε^2/4 := by
      unfold δ
      have : 0 < (n+1:ℝ) := by positivity
      field_simp
      linarith only [sq_pos_of_pos he]
    obtain ⟨L,hL⟩ := ih δ hd
    obtain ⟨K,hK⟩ := exists_nat_gt (max (5*(L:ℝ)) (max (5/δ) (1/ε)))
    obtain ⟨ha,hb,hk⟩ : 5*(L:ℝ) < K ∧ 5/δ < K ∧ 1/ε < K := by simpa only [max_lt_iff] using hK
    have ha' : 5*L ≤ K := by exact_mod_cast ha.le
    have hb' : 5 ≤ δ*K := ((div_lt_iff₀' hd).mp hb).le
    have hk' : 1 ≤ ε*K := ((div_lt_iff₀' he).mp hk).le
    refine ⟨K,?_⟩
    intro d x c H hH hd₀ hs hx ht hc hc'
    obtain ⟨r,hr,hr',j,hj,hsep,hb⟩ := expansion c hc hc'
    obtain ⟨a,hz,hz'⟩ := combine hL hr ha' hb' hH hd₀ hs hx ht hsep hb
    have hcomp (i : Fin n) : (d (Fin.last n):ℝ) ≤ ε*d i.castSucc := by
      have h : (K:ℝ)*d (Fin.last n) ≤ d i.castSucc := by
        exact_mod_cast hs _ _ (Fin.castSucc_lt_last i)
      calc
        _ ≤ ε*K*d (Fin.last n) := le_mul_of_one_le_left (by positivity) hk'
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h he.le
    obtain ⟨w,hw,hw'⟩ := recover hd₀ hr hr' he (min_le_right ..) hd' hcomp hj hz hz'
    have hh : 2*ε ≤ η := by linarith only [show ε ≤ η/2 from min_le_left ..]
    exact ⟨w,fun i => (hw i).trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)),hw'⟩

theorem index : IndexTheorem := by
  intro n ε he
  obtain ⟨K,hK⟩ := strong n ε he
  refine ⟨4*K,?_⟩
  intro d x c hd hs hx ht hc hc'
  exact hK d x c (4*(1+∑ i, (d i:ℝ))) (by
    have : 0 ≤ (∑ i, (d i:ℝ)) := by positivity
    linarith) hd (fun i j h => le_trans (Nat.mul_le_mul_right _ (by omega)) (hs i j h))
    hx (fun i => by
      have h := ht i
      rw [Nat.cast_mul,Nat.cast_ofNat] at h
      linarith only [h]) hc hc'

theorem gap {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (C : ℕ) :
    ∀ᶠ M : ℕ in atTop, Gap r s C M :=
  eventual_gap index auxiliary hr hs C

theorem separate (C : ℕ) :
    ∀ᶠ M : ℕ in atTop, Progression.Separate M (C*M) :=
  eventual_separate index auxiliary C

#print axioms index
#print axioms gap
#print axioms separate

end Bounds.Roth
