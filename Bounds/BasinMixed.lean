import Bounds.BasinArithmetic
import Bounds.BasinRate

/-!
# A universal basin law on binary and ternary progressions

The logarithm of the modulus may be a fixed positive fraction of
the logarithm of the sample size. No exceptional residues are removed.
-/

noncomputable section
namespace Bounds.Basin
open Real Density Resample Filter
open scoped Classical

private theorem odd_precision :
    ∃ C B : ℕ, 0 < C ∧ 1 ≤ B ∧ ∀ (k n e v : ℕ),
      2^bits B k ≤ n → 2^(C*e) ≤ n → v < 3^e →
      ∀ P, Stable P → |oddClass P n e v-density P| ≤ 2*contraction^k := by
  obtain ⟨D,hD,K,hK,hg⟩ := odd_gap 1
  obtain ⟨A,hA⟩ := eventually_atTop.1 hg
  obtain ⟨R,_,hR⟩ := stable_scale
  obtain ⟨U,hU⟩ := exists_nat_gt K
  let B := R+A+1000*(U+1)+1
  refine ⟨1000*D,B,by positivity,by unfold B;omega,?_⟩
  intro k n e v hn he hv P hp
  have h₀ : B ≤ n := (show B ≤ bits B k by
    have := bits_lb B k;omega).trans (Nat.lt_two_pow_self.le.trans hn)
  have h₁ : D*e ≤ scale n := by
    have := Nat.le_log_of_pow_le (by decide : 1<2) he
    rw [mul_assoc] at this
    unfold scale
    omega
  have h₂ := hA n (by unfold B at h₀;omega) e v h₁ hv P hp
  have h₃ : ((U+1:ℕ)*2^k) ≤ scale n := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<1000)).mpr
    apply le_trans _ (Nat.le_log_of_pow_le (by decide : 1<2) hn)
    rw [mul_right_comm]
    have hh : (U+1)*1000 ≤ 2^B :=
      le_trans (by unfold B;omega) Nat.lt_two_pow_self.le
    exact (Nat.mul_le_mul_right _ hh).trans (by
      rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega : B+k ≤ B+12*k))
  have h₄ : 0 < scale n := lt_of_lt_of_le (by positivity) h₃
  have hu : K * 2^k ≤ scale n := by
    have hU' : K ≤ U+1 := by linarith
    apply le_trans (mul_le_mul_of_nonneg_right hU' (by positivity))
    exact_mod_cast h₃
  have h₅ : K/(scale n:ℝ)^1 ≤ contraction^k := by
    rw [pow_one]
    exact le_trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by simpa using hu : K*2^k ≤ 1*(scale n:ℝ))) (rough k)
  have hf := (hR k).limit hp (N:=3^e*n) (by
    apply le_trans _ (hn.trans (Nat.le_mul_of_pos_left n (by positivity : 0<3^e)))
    apply Nat.pow_le_pow_right (by decide : 0<2)
    apply Nat.pow_le_pow_right (by decide : 0<2)
    unfold B
    omega)
  apply le_trans (abs_sub_le _ (freq P (3^e*n)) _)
  linarith only [hf,h₂,h₅]

private theorem large_root {B k N : ℕ} (hb : 1 ≤ B) (hn : 2^(2^(B+1+12*k)) ≤ N) :
    2^bits B k ≤ Nat.sqrt N ∧ (4:ℝ) ≤ contraction^k*Nat.sqrt N := by
  have ht : 2^bits B k ≤ Nat.sqrt N := by
    rw [Nat.le_sqrt,←pow_add,bits,←two_mul,←pow_succ',show B+12*k+1=B+1+12*k by omega]
    exact hn
  refine ⟨ht,?_⟩
  have hl : k+2 ≤ bits B k := by have := bits_lb B k;omega
  have hu : 4*2^k ≤ Nat.sqrt N := by
    rw [show 4=2^2 from rfl,←pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2+k ≤ bits B k)).trans ht
  apply le_trans _ (mul_le_mul_of_nonneg_right (rough k) (Nat.cast_nonneg (α:=ℝ) (Nat.sqrt N)))
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  exact_mod_cast hu

private theorem large_sample {N k : ℕ} (ht : (4:ℝ) ≤ contraction^k*Nat.sqrt N)
    (hs : 1 ≤ Nat.sqrt N) :
    2*(Nat.sqrt N:ℝ)+1 ≤ contraction^k*N := by
  have h : (Nat.sqrt N:ℝ)*Nat.sqrt N ≤ N := by
    exact_mod_cast Nat.le_sqrt.mp (le_refl (Nat.sqrt N))
  have hh : (1:ℝ) ≤ Nat.sqrt N := by exact_mod_cast hs
  linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg contraction_pos.le k),
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) (Nat.sqrt N)),hh]

theorem mixed :
    ∃ C B : ℕ, 0 < C ∧ ∀ (k N b e a : ℕ),
      2^(2^(B+12*k)) ≤ N → 2^(C*(b+e)) ≤ N → a < 2^b*3^e →
      ∀ P, Stable P →
      |mass N (fun i => P (2^b*3^e*i+a)) / N - density P| ≤ 5*contraction^k := by
  obtain ⟨C,B,hC,hB,h⟩ := odd_precision
  refine ⟨2*C,B+1,by positivity,?_⟩
  intro k N b e a hn he ha P hp
  obtain ⟨j,u,hj,hu,hq⟩ := strip ha hp
  have hm : mass N (fun i => P (2^b*3^e*i+a)) = classMass N j u P := by
    unfold classMass
    rw [show (fun i => P (2^b*3^e*i+a)) = (fun i => P (3^j*i+u)) by
      funext i;exact propext (hq i)]
  obtain ⟨ht,ht'⟩ := large_root hB hn
  have hs : 1 ≤ Nat.sqrt N := (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans ht
  have hp' : 0 < N := lt_of_lt_of_le (by positivity) hn
  have hr : 2^(C*j) ≤ Nat.sqrt N := by
    rw [Nat.le_sqrt,←pow_add,←two_mul,←mul_assoc]
    exact (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left _ hj)).trans he
  have hcp := contraction_pos
  have hg := class_count (by positivity : 0 ≤ 2*contraction^k)
    (by linarith only [ht'] : 1 ≤ 2*contraction^k*Nat.sqrt N) hp
    (e:=j) (fun n hn v hv => h k n j v (ht.trans hn) (hr.trans hn) hv P hp) N hu
  rw [hm,show classMass N j u P/N-density P =
      (classMass N j u P-density P*N)/N by field_simp,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),div_le_iff₀ (by positivity)]
  linarith only [hg,large_sample ht' hs]

#print axioms mixed
end Bounds.Basin
