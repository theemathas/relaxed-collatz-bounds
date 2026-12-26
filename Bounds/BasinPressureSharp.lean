import Bounds.BasinPressureMedian

/-!
# Uniform lower-tail pressure with logarithmic error

To remove rounding losses, strip off all initial halvings and then
one up. Each permissible initial run costs at most one copy of the
CDF count with one fewer up. The logarithmic loss suffices even at
the zero endpoint of the support.
-/
noncomputable section
namespace Bounds.BasinMean
open Density Real Finset Rejoin RelaxedCollatz
open scoped Classical

variable {a b x y t s n : ℕ} {p q : ℝ}

private theorem strip_up (h : Runs x a b y) (ha : a ≤ t+1) :
    ∃ s ≤ b, ∃ z : ℕ, x=2^s*z ∧ best (b-s) (3*z+1) ≤ t := by
  induction h with
  | nil x => exact ⟨0,le_rfl,x,by simp,by simp⟩
  | @up x y a b h _ =>
    exact ⟨0,Nat.zero_le _,x,by simp,by rw [Nat.sub_zero];exact (best_le h).trans (by omega)⟩
  | @down x y a b h ih =>
    obtain ⟨s,hs,z,rfl,ht⟩ := ih ha
    exact ⟨s+1,by omega,z,by rw [pow_succ',mul_assoc],by rwa [Nat.succ_sub_succ]⟩

private theorem low_extend (h : s ≤ n) (t : ℕ) : low (n-s) t ≤ low n t := by
  have h₀ : 1 ≤ low s 0 := by
    have h₁ : best s 0 = 0 := Nat.eq_zero_of_le_zero (best_le (by
      simpa using Runs.halve 0 s : Runs 0 0 s 0))
    apply le_trans _ (mass_mono (P:=fun _ => True) (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) _)
    · simp [mass]
    intro x hx _
    rw [show x=0 by omega,h₁]
  have he := concat s (n-s) 0 t
  rw [Nat.add_sub_of_le h,zero_add] at he
  exact (le_mul_of_one_le_left (low_pos ..).le h₀).trans he

theorem low_step (n t : ℕ) : low n (t+1) ≤ (n+1:ℝ)*low n t := by
  let Q := fun s x : ℕ => x%2^s=0 ∧ ∃ z : ℕ, best (n-s) z ≤ t ∧ z+0=3^1*(x/2^s)+1
  have hh (x : ℕ) (_ : x < 2^n) (hx : best n x ≤ t+1) : ∃ s < n+1, Q s x := by
    obtain ⟨y,p⟩ := best_run n x
    obtain ⟨s,hs,z,rfl,ht⟩ := strip_up p hx
    exact ⟨s,Nat.lt_succ_of_le hs,by simp,3*z+1,ht,by simp⟩
  have hc (s : ℕ) (hs : s < n+1) : mass (2^n) (Q s) ≤ low n t :=
    (count_exact (Nat.le_of_lt_succ hs) 1 0 1 t 0).trans (low_extend (Nat.le_of_lt_succ hs) _)
  simpa [low] using mass_bind Q hh hc

theorem logCDF_step (n t : ℕ) : logCDF n (t+1) ≤ logCDF n t + log (n+1:ℝ) := by
  have h := log_le_log (low_pos ..) (low_step n t)
  rw [log_mul (by positivity) (low_pos ..).ne'] at h
  unfold logCDF
  linarith only [h]

theorem envelope_mono (hp : 0 ≤ p) (h : p ≤ q) : envelope p ≤ envelope q := by
  letI : Nonempty (Set.Ici (0:ℝ)) := ⟨⟨0,show (0:ℝ) ≤ 0 from le_rfl⟩⟩
  apply le_ciInf
  intro θ
  exact (envelope_le hp θ.property).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h θ.property))

theorem sharp_cdf :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ p : ℝ, 0 ≤ p →
      0 ≤ n*envelope p-logCDF n ⌊p*n⌋₊ ∧
      n*envelope p-logCDF n ⌊p*n⌋₊ ≤ C+13*log (n+1:ℝ) := by
  obtain ⟨K,hk,h⟩ := integer_rate
  have hK := zero_lt_one.trans_le hk
  refine ⟨2*log 4+4*log K,add_pos_of_pos_of_nonneg
    (mul_pos (by norm_num) (log_pos (by norm_num))) (mul_nonneg (by norm_num) (log_nonneg hk)),?_⟩
  intro n hn p hp
  refine ⟨sub_nonneg.mpr (logCDF_upper hp hn),?_⟩
  let t := ⌊p*n⌋₊
  have he : p ≤ ↑(t+1:ℕ)/(n:ℝ) := (le_div_iff₀ (by positivity)).mpr
    (by rw [Nat.cast_add,Nat.cast_one];exact (Nat.lt_floor_add_one _).le)
  have hs := (h n hn (t+1)).2
  have hu := mul_le_mul_of_nonneg_left (envelope_mono hp he) (Nat.cast_nonneg (α:=ℝ) n)
  unfold penalty feeTilt at hs
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) hK.ne',log_pow] at hs
  norm_num at hs hu
  linarith only [hu,hs,logCDF_step n t]

#print axioms sharp_cdf
end Bounds.BasinMean
