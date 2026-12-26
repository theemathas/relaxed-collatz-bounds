import Bounds.LadderGateLaw
import Bounds.LadderTrackLocal

/-!
# The terminal error is tight at its own scale

Once the initial cutoff has logarithm at least 10z, the simultaneous
error on thresholds from 2^u to 2^z is O(√z) in probability. The lower
threshold can be fixed after specifying the desired probability.
-/

noncomputable section
namespace Bounds.Track
open Real Density Finset Variable Resample Plan Filter
open scoped Classical

variable {x z d t k u M N L : ℕ} {y A D C : ℝ}

def Fails (u z : ℕ) (A : ℝ) (x : ℕ) := ¬Near u z A x

theorem odd (hz : 1≤z) (hu : 1≤u) (hc : 0<C) (h : 10*z ≤ log N)
    (hl : log N ≤ 2000*z) (hd : ∀ n : ℕ,
      mass n (fun x => ¬Clock.Accurate C u x) ≤ n*D) :
    Gate.freq (Fails u z (factor C u)) N ≤ 2*D+1/z := by
  obtain ⟨hn,h₂⟩ := large hz h
  have h₁ : log (2*N:ℕ) ≤ 2500*z := by
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
    linarith only [hl,Clock.log2_bounds.2,show (1:ℝ)≤z by exact_mod_cast hz]
  rw [Gate.freq,div_le_iff₀ (by positivity)]
  apply (Peak.odd_le ..).trans
  apply (base hz hu hc h₁).trans
  apply (add_le_add (hd _) h₂).trans_eq
  push_cast
  ring

theorem split (hl : M ≤ L) (hu : L ≤ M+1) :
    mass (L+M) (Fails u z A) ≤ mass L (Fails u z A) + (2:ℝ)^z +
      mass M (fun i => Fails u z A (2*i+1)) := by
  have h₁ (P : ℕ → Prop) :
      mass (L+M) P = mass L (fun i => P (2*i))+mass M (fun i => P (2*i+1)) := by
    simp only [mass_eq]
    rcases eq_or_lt_of_le hl with h|h
    · subst L
      rw [←two_mul,sum_even_odd]
    have he : L=M+1 := by omega
    rw [he,show M+1+M=2*M+1 by omega,sum_range_succ,sum_even_odd,
      sum_range_succ _ M]
    ring
  rw [h₁]
  apply add_le_add_left
  apply le_trans (mass_mono (Q:=fun x => Fails u z A x ∨ x<2^z) le_rfl ?_)
  · exact (mass_or ..).trans (add_le_add le_rfl (by exact_mod_cast mass_small L (2^z)))
  intro x _ h
  by_cases hx : x < 2^z
  · exact .inr hx
  have hp : 0 < 2^z := by positivity
  exact .inl fun hc => h ((even_shift (by omega : 2^z < 2*x)).mp hc)

theorem all (hz : 1≤z) (hu : 1≤u) (hc : 0<C) (hp : 0≤D)
    (ho : ∀ m : ℕ, 10*z ≤ log m → Gate.freq (Fails u z (factor C u)) m ≤ 2*D+1/z+1/z)
    (hd : ∀ n : ℕ, mass n (fun x => ¬Clock.Accurate C u x) ≤ n*D)
    (h : 10*z ≤ log N) :
    mass N (Fails u z (factor C u)) ≤ N*(2*D+3/z) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    obtain ⟨hn,h₂⟩ := large hz h
    rcases le_or_gt (log N) (2500*z) with hl|hl
    · apply (base hz hu hc hl).trans
      apply (add_le_add (hd _) h₂).trans
      rw [show (3:ℝ)/z = 3*(1/z) by ring]
      linarith only [mul_nonneg (Nat.cast_nonneg N) hp,
        mul_nonneg (Nat.cast_nonneg N) (by positivity : 0≤(1:ℝ)/z)]
    have hz' : (1:ℝ)≤z := by exact_mod_cast hz
    have hn' : 1<N := by
      by_contra! hh
      rw [show N=1 by omega,Nat.cast_one,log_one] at hl
      linarith only [hl,hz']
    let M := N/2
    let L := N-M
    have he : N=L+M := by unfold L M;omega
    have h₁ : L<N := by unfold L M;omega
    have h₃ : M ≤ L := by unfold L M;omega
    have h₄ : L ≤ M+1 := by unfold L M;omega
    have hm : 0<M := by unfold M;omega
    have hml : 10*z ≤ log M := by
      have hh := log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr (show N≤3*M by omega))
      rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at hh
      linarith only [hl,hh,hz',log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
    have h₅ := (div_le_iff₀ (Nat.cast_pos.mpr hm)).mp (ho M hml)
    have h₆ := ih L h₁ (hml.trans (log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr h₃)))
    rw [he,Nat.cast_add]
    apply (split h₃ h₄).trans
    apply (add_le_add (add_le_add h₆ (large hz hml).2) h₅).trans_eq
    ring

theorem terminal :
    ∃ C a K : ℝ, 0<C ∧ 0<a ∧ 0<K ∧
      ∀ᶠ z : ℕ in atTop, ∀ u N : ℕ, 1≤u → 10*z ≤ log N →
        mass N (Fails u z (factor C u)) ≤ N*(2*(K*exp (-a*u))+3/z) := by
  obtain ⟨C,a,K,hc,ha,hk,h⟩ := Clock.uniform
  refine ⟨C,a,K,hc,ha,hk,?_⟩
  filter_upwards [Gate.globalize,eventually_ge_atTop 1] with z hg hz u N hu hn
  have hd (n : ℕ) : mass n (fun x => ¬Clock.Accurate C u x) ≤ n*(K*exp (-a*u)) := by
    rw [←mul_assoc]
    exact h u n hu
  refine all hz hu hc (by positivity) ?_ hd hn
  exact hg _ _ (fun d he => (stable he u (factor C u)).neg)
    (fun _ he hl => odd hz hu hc he hl hd)

#print axioms terminal
end Bounds.Track
