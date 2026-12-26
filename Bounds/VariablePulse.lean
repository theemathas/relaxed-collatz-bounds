import Bounds.VariableMaximum

/-! A discrete replacement for random fractional smoothing. At a cut
after j halvings, sample all multiples of 1/2^j in the preceding cell
of width 3^m/2^j. The remainder modulo 2^j gives a fixed phase and the
integer part ranges through an ordinary interval. -/

noncomputable section
namespace Bounds.Variable
open Density Aggregate Finset Real
open scoped Classical

variable {x j m h N : ℕ} {t l w R V r : ℝ}

theorem interval (ht : 0 ≤ t) (hl : 0 < l) (hw : 0 ≤ w) (hw' : w < 1)
    (hR : 0 ≤ R) (hr : 0 ≤ r) (hE : Estimate h t l V) (hv : exp V ≤ r*R) (N : ℕ) :
    mass N (Reached t l w R h) ≤ (N+(2:ℝ)^h)*r := by
  have hp : 0 < R := by
    by_contra! hn
    exact (exp_pos V).not_ge (hv.trans (mul_nonpos_of_nonneg_of_nonpos hr hn))
  let P := Reached t l w R h
  have hP : mass (2^h) P ≤ ((2^h:ℕ):ℝ)*r := by
    apply le_of_mul_le_mul_right _ hp
    apply (maximum ht hw hl hR h).trans
    rw [mul_assoc,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left ((hE w hw hw').trans hv) (by positivity)
  have hf (x : ℕ) : (if P (x%2^h) then (1:ℝ) else 0) = if P x then 1 else 0 := by
    have h : P (x%2^h) ↔ P x := reached_mod ht hw (Nat.mod_mod _ _)
    simp only [h]
  have hs (u : ℕ) : mass (2^h) (fun i => P (u+i)) ≤ ((2^h:ℕ):ℝ)*r := by
    rw [mass_eq]
    rw [mass_eq] at hP
    simpa only [one_mul] using ((sum_odd (b:=h) (fun x => if P x then (1:ℝ) else 0)
      hf u 1 (by decide)).le.trans hP)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using mass_complete (N:=N) (by positivity) hr hs

theorem mass_chunk (m n : ℕ) (P : ℕ → Prop) :
    mass (m*n) P = ∑ i ∈ range m, mass n (fun k => P (i+m*k)) := by
  simp_rw [mass_eq]
  rw [sum_chunk]

def pulse (t l R : ℝ) (j h v : ℕ) :=
  Reached t l (((v%2^j:ℕ):ℝ)/2^j) R h (v/2^j)

theorem mass_pulse (ht : 0 ≤ t) (hl : 0 < l) (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hE : Estimate h t l V) (hv : exp V ≤ r*R) (hN : 2^(j+h) ≤ N) :
    mass N (pulse t l R j h) ≤ 3*N*r := by
  let n := N/2^j+1
  have hn : N < 2^j*n := Nat.lt_mul_div_succ N (by positivity)
  apply le_trans (mass_mono (Q:=pulse t l R j h) hn.le (fun _ _ hx => hx))
  rw [mass_chunk]
  calc
    _ ≤ ∑ _i ∈ range (2^j), ((n:ℝ)+2^h)*r := by
      refine sum_le_sum (fun i hi => ?_)
      have h₁ := mem_range.mp hi
      simp only [pulse,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h₁,
        Nat.add_mul_div_left _ _ (show 0 < 2^j by positivity),Nat.div_eq_of_lt h₁,zero_add]
      apply interval ht hl (by positivity) _ hR hr hE hv
      exact (div_lt_one (by positivity)).mpr (by exact_mod_cast h₁)
    _ ≤ 3*N*r := by
      rw [sum_const,nsmul_eq_mul,←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hr
      have h₁ : 2^j*n ≤ N+2^j := by
        unfold n
        rw [Nat.mul_succ]
        exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
      have h₂ : 2^j ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j ≤ j+h)).trans hN
      rw [card_range,mul_add]
      push_cast
      exact_mod_cast (show 2^j*n+2^j*2^h ≤ 3*N by rw [←pow_add]; omega)

theorem mass_shift {P : ℕ → Prop} (hp : ¬ P 0) (N : ℕ) :
    mass N P ≤ mass N (fun i => P (i+1)) := by
  have h := sum_range_succ' (fun i => if P i then (1:ℝ) else 0) N
  rw [sum_range_succ,if_neg hp,add_zero] at h
  rw [mass_eq,mass_eq,←h]
  exact le_add_of_nonneg_right (by split <;> norm_num)

theorem amplify {P Q : ℕ → Prop} (hp : ¬ P 0) (d N : ℕ)
    (g : ∀ x, P (x+1) → ∀ u < d, Q (u+d*x)) :
    d * mass N P ≤ mass (d*N) Q := by
  rw [mass_chunk]
  have h (i : ℕ) (hi : i ∈ range d) :
      mass N P ≤ mass N (fun x => Q (i+d*x)) :=
    (mass_shift hp N).trans (mass_mono le_rfl (fun x _ hh => g x hh i (mem_range.mp hi)))
  have h' := sum_le_sum h
  simpa only [sum_const,card_range,nsmul_eq_mul] using h'

theorem project {P : ℕ → Prop} (hp : ¬ P 0)
    (ht : 0 ≤ t) (hl : 0 < l) (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hE : Estimate h t l V) (hv : exp V ≤ r*R) (hN : 2^(j+h) ≤ 3^m*N)
    (g : ∀ x, P (x+1) → ∀ u < 3^m, pulse t l R j h (u+3^m*x)) :
    mass N P ≤ 3*N*r := by
  have hh := (amplify hp _ N g).trans (mass_pulse ht hl hR hr hE hv hN)
  apply le_of_mul_le_mul_left _ (show 0 < ((3^m:ℕ):ℝ) by positivity)
  apply hh.trans
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

end Bounds.Variable
