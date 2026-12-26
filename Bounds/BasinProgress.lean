import Bounds.BasinDensity
import Bounds.ProgressGap

/-!
# Ternary progressions on the odd inputs

The projection to additional trits makes the full comparison uniform
in the initial residue. Invariance lets us test after any clock value.
-/
noncomputable section
namespace Bounds.Basin
open Real Density Resample Tao Finset Filter Prefix
open scoped Classical

def oddClass (P : ℕ → Prop) (N e a : ℕ) :=
  mass N (fun x => P (2*(3^e*x+a)+1)) / N

section estimate
open Progress hiding freq
variable {r N e a b A B : ℕ} {P : ℕ → Prop} {K : ℝ}

private theorem selected (hr : 0 < r) (ha : a < 3^e) (S : Finset ℕ) (N : ℕ)
    (hp : Stable P) :
    (∑ b ∈ S, chosen N r e a b (fun _ => P)) ≤
      mass N (fun x => P (2*(3^e*x+a)+1)) := by
  apply le_trans (sum_le_sum fun b _ => pack_le N r e a b hr _)
  apply le_trans _ (class_count ha (fun x => P (2*x+1)) N)
  have hs : (pack S (span N) r e).image (readAt r e) ⊆ range (3^e*N) := by
    intro x hx
    obtain ⟨⟨b,w,i,j⟩,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨_,hw,hi,hj⟩ := mem_pack.mp hu
    exact mem_range.mpr (post_lt hr hw hi (fit e hj))
  rw [mass_eq]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (f:=fun x => units
    (P (2*x+1) ∧ x ≡ a [MOD 3^e])) (fun _ _ _ => units_nn _))
  rw [sum_image (read_inj hr),pack,sum_sigma]
  refine sum_le_sum fun b hb => ?_
  rw [packed,sum_product]
  refine sum_le_sum fun w hw => ?_
  rw [sum_product]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => units_mono ?_
  rintro ⟨hy,he⟩
  refine ⟨(hp.iter (b+r) _).mp ?_,he⟩
  change P (ordinary^[b+r] (2*post r e b w i j+1))
  rw [post_run hr hw]
  exact hy

private theorem packed_le (hl : Lift A B K) (he : 1 ≤ e) (hr : B*e ≤ r)
    (ht : 0<r) (hn : 0<N) (ha : a < 3^e) (hp : Stable P) (S : Finset ℕ) :
    sumAt N r e (fun _ => P) S ≤
      oddClass P N e a + S.card * (K/(r:ℝ)^A) := by
  have p (b : ℕ) : stack (span N) r e (fun _ => P) b / (↑(3^e*N:ℕ):ℝ) ≤
      chosen N r e a b (fun _ => P) / N + K/(r:ℝ)^A := by
    rw [←Progress.left,←Progress.right]
    exact hl b e r he hr _ (test_unit hn _ _ _) _
  have h := sum_le_sum (s:=S) (fun b _ => p b)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,div_eq_mul_inv,←sum_mul] at h
  apply h.trans
  apply add_le_add_left
  rw [←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (selected ht ha S N hp) (by positivity)

private theorem class_lower (hl : Lift (A+1) B K) (hk : 0<K)
    (hN : 2^(1000*r) ≤ N) (hr : 1 ≤ r)
    (hg : 2*(r:ℝ)^A ≤ 2^r) (ht : Full r 1 (1/(r:ℝ)^A))
    (he : 1 ≤ e) (hb : B*e ≤ r) (ha : a < 3^e) (hp : Stable P) :
    freq P (3^e*N) ≤ oddClass P N e a + (2+3*K)/(r:ℝ)^A := by
  have hn : 0<N := lt_of_lt_of_le (by positivity) hN
  have hu := packed_le hl he hb hr hn ha hp (good r 1)
  have hv : sumAt N r e (fun _ y => ¬P y) (good r 1) ≤ freq (fun x => ¬P x) (3^e*N) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Resample.count hr (fun _ _ _ h => fit e h)
    intro b _ x
    exact (hp.compl.iter _ _).mp
  have hm := sum_mass hN hr hg ht e (fun _ => P)
  have h₀ : (0:ℝ)<r := by exact_mod_cast hr
  have hw : ((good r 1).card:ℝ)*(K/(r:ℝ)^(A+1)) ≤ 3*K/(r:ℝ)^A := by
    have h₁ : ((good r 1).card:ℝ) ≤ 3*r := by
      exact_mod_cast (card_filter_le (range (3*r)) _).trans_eq (card_range _)
    apply (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ K/(r:ℝ)^(A+1))).trans
    rw [pow_succ]
    exact le_of_eq (by field_simp)
  rw [add_div]
  linarith only [hu,hv,hm,hw,freq_compl P (by positivity : 0<3^e*N)]

private theorem class_gap (hl : Lift (A+1) B K) (hk : 0<K)
    (hN : 2^(1000*r) ≤ N) (hr : 1 ≤ r)
    (hg : 2*(r:ℝ)^A ≤ 2^r) (ht : Full r 1 (1/(r:ℝ)^A))
    (he : 1 ≤ e) (hb : B*e ≤ r) (ha : a < 3^e) (hp : Stable P) :
    |oddClass P N e a - freq P (3^e*N)| ≤ (2+3*K)/(r:ℝ)^A := by
  have hn : 0<N := lt_of_lt_of_le (by positivity) hN
  have h₀ : oddClass P N e a + oddClass (fun x => ¬P x) N e a = 1 := by
    rw [oddClass,oddClass,←add_div,mass_compl (fun x => P (2*(3^e*x+a)+1)),
      div_self (by positivity)]
  apply abs_le.mpr
  exact ⟨by linarith only [class_lower hl hk hN hr hg ht he hb ha hp],
    by linarith only [freq_compl P (by positivity : 0<3^e*N),h₀,
      class_lower hl hk hN hr hg ht he hb ha hp.compl]⟩

end estimate

theorem odd_gap (A : ℕ) :
    ∃ B : ℕ, 0<B ∧ ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ e a : ℕ, B*e ≤ scale N → a < 3^e → ∀ P, Stable P →
        |oddClass P N e a - freq P (3^e*N)| ≤ K/(scale N:ℝ)^A := by
  obtain ⟨B,hb,K,hk,h⟩ := extra_projected decay (A+1)
  refine ⟨B,hb,2+3*K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1, high_scale.eventually (eventually_ge_atTop 1),
    high_scale.eventually (large A),high_scale.eventually (full A (by norm_num : (0:ℝ)<1))]
    with N hn hd hg hf e a he ha P hp
  cases e with
  | zero =>
    rw [pow_zero] at ha
    have : a = 0 := by omega
    simp [this,oddClass,freq]; positivity
  | succ e => exact class_gap h hk (high_size N hn) hd hg hf.1 (by omega) he ha hp

end Bounds.Basin
