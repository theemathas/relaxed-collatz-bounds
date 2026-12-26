import Bounds.AggregatePair

/-! Sum the reduced-price child products over the prefix exception
count and over cuts. The two price reductions pay the whole series.
The number of admissible cuts pays the linear union bound over j. -/

noncomputable section
namespace Bounds.Aggregate
open Density Real Finset
open scoped Classical

variable {t t₁ t₂ l w δ M N H : ℝ} {b x j : ℕ}

theorem avg_sum (b : ℕ) (S : Finset ℕ) (F : ℕ → ℕ → ℝ) :
    avg b (fun x => ∑ i ∈ S, F i x) = ∑ i ∈ S, avg b (F i) := by
  unfold avg
  rw [sum_comm]
  simp_rw [div_eq_mul_inv, sum_mul]

theorem sum_weight (hd : 0 < δ) (n : ℕ) : ∑ f ∈ range n, weight δ f ≤ 1/δ := by
  suffices δ*(∑ f ∈ range n, weight δ f) ≤ 1-exp (-δ*n) by
    rw [le_div_iff₀ hd,mul_comm]
    linarith only [this,exp_pos (-δ*n)]
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp δ) (weight_pos δ n).le
    rw [weight,←exp_add,show δ+-δ*(n+1:ℝ) = -δ*n by ring] at h
    rw [sum_range_succ,Nat.cast_succ,weight]
    linarith only [h,ih]

def bucket (t₁ t₂ l w δ : ℝ) (b j x : ℕ) :=
  ∑ f ∈ range (b+1), weight δ f * pair t₁ t₂ l w b j f x

theorem bucket_nonneg (t₁ t₂ l w δ : ℝ) (b j x : ℕ) :
    0 ≤ bucket t₁ t₂ l w δ b j x :=
  sum_nonneg fun _ _ => mul_nonneg (weight_pos ..).le (pair_pos ..).le

theorem avg_bucket (hw : 0 ≤ w) (hw' : w < 1) (hj : j ≤ b) (ht : 0 ≤ t₂)
    (hd : 0 < δ) (L : Estimate j t₁ l M) (R : Estimate (b-j) t₂ l N)
    (h : exp (M+N) ≤ δ*H) :
    avg b (bucket t₁ t₂ l w δ b j) ≤ H := by
  unfold bucket
  rw [avg_sum]
  calc
    _ ≤ ∑ f ∈ range (b+1), weight δ f * exp (M+N) := by
      apply sum_le_sum
      intro f _
      rw [avg_mul]
      exact mul_le_mul_of_nonneg_left (avg_pair hw hw' hj ht L R f) (weight_pos ..).le
    _ ≤ (1/δ)*(δ*H) := by
      rw [←sum_mul]
      exact mul_le_mul (sum_weight hd _) h (exp_pos _).le (by positivity)
    _ = H := by field_simp

def pile (T : ℕ → ℝ) (l w δ : ℝ) (b x : ℕ) :=
  ∑ j ∈ middle b, bucket (T j) (T (b-j)) l w δ b j x

theorem pile_nonneg (T : ℕ → ℝ) (l w δ : ℝ) (b x : ℕ) :
    0 ≤ pile T l w δ b x :=
  sum_nonneg fun _ _ => bucket_nonneg ..

variable {T U : ℕ → ℝ}

def Child (t l δ : ℝ) (T U : ℕ → ℝ) (j : ℕ) : Prop :=
  0 ≤ T j ∧ 2*δ ≤ l*(t - T j) ∧ Estimate j (T j) l (U j)

theorem mid_flip (hj : j ∈ middle b) : b-j ∈ middle b := by
  rw [mid_iff] at hj ⊢
  omega

theorem avg_pile (hw : 0 ≤ w) (hw' : w < 1) (hd : 0 < δ) (hH : 0 ≤ H)
    (hc : ∀ j ∈ middle b, Child t l δ T U j)
    (h : ∀ j ∈ middle b, exp (U j+U (b-j)) ≤ δ*H) :
    avg b (pile T l w δ b) ≤ b*H := by
  unfold pile
  rw [avg_sum]
  calc
    _ ≤ ∑ _j ∈ middle b, H := by
      refine sum_le_sum (fun j hj => ?_)
      have h' := hc (b-j) (mid_flip hj)
      exact avg_bucket hw hw' (mid_iff.mp hj).1.le h'.1 hd (hc j hj).2.2 h'.2.2 (h j hj)
    _ ≤ b*H := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mid_card b)) hH

theorem paid {a y n z e : ℕ} (hb : 1000 ≤ b) (hl : 0 < l) (hd : 0 < δ)
    (hw : 0 ≤ w) (s : Start w x a y) (p : Trace y n b z e) (he : 0 < e) (hn : 2*n ≤ b)
    (hp : cost t w x b = a+(n:ℝ)+t*e)
    (hc : ∀ j ∈ middle b, Child t l δ T U j) :
    (b:ℝ)*payoff t l w b x ≤ 100*pile T l w δ b x := by
  obtain ⟨S,hS,hcard,hcut⟩ := many_cuts p s.1 s.2 hn hb
  have hsum : S.card * payoff t l w b x ≤ pile T l w δ b x := by
    rw [←nsmul_eq_mul,←sum_const]
    unfold pile
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => bucket_nonneg ..))
    refine sum_le_sum (fun j hj => ?_)
    have h₁ := hc _ (hS hj)
    have h₂ := hc _ (mid_flip (hS hj))
    obtain ⟨f,hf,h⟩ := cut_bound hw (mid_iff.mp (hS hj)).1.le h₁.1 h₂.1 hl hd
      h₁.2.1 h₂.2.1 s he (by omega) hp (hcut j hj)
    exact h.trans (single_le_sum (f:=fun f => weight δ f*pair (T j) (T (b-j)) l w b j f x)
      (fun _ _ => mul_nonneg (weight_pos ..).le (pair_pos ..).le) hf)
  have hcard' : (b:ℝ) ≤ 100*S.card := by exact_mod_cast hcard
  linarith only [mul_le_mul_of_nonneg_right hcard' (payoff_pos t l w b x).le,hsum]

end Bounds.Aggregate
