import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Real.Basic
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Confluent interpolation using distance weights. The node removed
at each division maximizes the remaining product of reciprocal distances,
so the small Taylor coefficients keep a common precision budget. -/

noncomputable section
namespace Bounds.Entropy.Arch
open Polynomial

variable {x y e ε c A : ℝ} {P Q : ℝ[X]} {j : ℕ}

private lemma taylor_subst (h : P = (X-C y)*Q+C e) :
    taylor x P = X*(taylor x Q)+C (x-y)*(taylor x Q)+C e := by
  rw [h, map_add,taylor_mul,map_sub,taylor_X,taylor_C,taylor_C,map_sub]
  ring

private lemma jet_zero (h : P = (X-C y)*Q+C e) :
    (taylor x P).coeff 0 = (x-y)*(taylor x Q).coeff 0 + e := by
  rw [taylor_subst h,coeff_add,coeff_add,coeff_X_mul_zero,coeff_C_mul,coeff_C_zero,zero_add]

private lemma jet_succ (h : P = (X-C y)*Q+C e) :
    (taylor x P).coeff (j+1) = (taylor x Q).coeff j + (x-y)*(taylor x Q).coeff (j+1) := by
  rw [taylor_subst h,coeff_add,coeff_add,coeff_X_mul,coeff_C_mul,coeff_C,if_neg (by omega),add_zero]


private lemma bound_quotient (h : P = (X-C y)*Q+C e)
    (hxy : |x-y| ≤ 1/16) (ha : 0 ≤ A)
    (hp : ∀ i, |(taylor x P).coeff i| ≤ A) (j : ℕ) :
    |(taylor x Q).coeff j| ≤ 2*A := by
  suffices h' : ∀ k, (taylor x Q).natDegree < j+k → |(taylor x Q).coeff j| ≤ 2*A from
    h' ((taylor x Q).natDegree+1) (by omega)
  intro k
  induction k generalizing j with
  | zero =>
    intro hj
    rw [coeff_eq_zero_of_natDegree_lt (by omega),abs_zero]
    positivity
  | succ k ih =>
    intro hj
    have hq := ih (j+1) (by omega)
    have hr := hp (j+1)
    rw [jet_succ h] at hr
    have ht := abs_add_le ((taylor x P).coeff (j+1))
      (-((x-y)*(taylor x Q).coeff (j+1)))
    rw [jet_succ h,add_neg_cancel_right,abs_neg,abs_mul] at ht
    linarith only [ht,hr,ha,mul_le_mul hxy hq (abs_nonneg _) (by norm_num)]

private lemma restore (h : P = (X-C y)*Q+C e) (hxy : |x-y| ≤ 1/16)
    (ha : 0 ≤ A) (he : |e| ≤ ε) {k : ℕ}
    (hq : ∀ i, |(taylor x Q).coeff i| ≤ 16^i * (2*ε + (2*A)*(1/4)^k)) (j : ℕ) :
    |(taylor x P).coeff j| ≤ 16^j * (2*ε + A*(1/4)^(k+1)) := by
  have hε := (abs_nonneg _).trans he
  cases j with
  | zero =>
    rw [jet_zero h,pow_zero,one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hm := mul_le_mul hxy (hq 0) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/16)
    rw [pow_zero,one_mul] at hm
    rw [pow_succ]
    have H : 0 ≤ A * (1/4:ℝ)^k := by positivity
    linarith only [hm,he,hε,H]
  | succ j =>
    rw [jet_succ h]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,pow_succ (16:ℝ),pow_succ (1/4:ℝ)]
    have hm := mul_le_mul hxy (hq (j+1)) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/16)
    rw [pow_succ] at hm
    linarith only [hm,hq j,mul_nonneg (show (0:ℝ) ≤ 16^j by positivity) hε]


def weight (c z y : ℝ) := if z = y then c else 2 / |z-y|

def cost (c : ℝ) (s : Multiset ℝ) (z : ℝ) := (s.map (weight c z)).prod

private lemma cost_cons (s : Multiset ℝ) (z y : ℝ) :
    cost c (y ::ₘ s) z = cost c s z * weight c z y := by
  simp [cost,mul_comm]

private lemma cost_ge {s : Multiset ℝ} {z : ℝ}
    (hg : ∀ y ∈ s, 1 ≤ weight c z y) : 1 ≤ cost c s z := by
  induction s using Multiset.induction_on with
  | empty => simp [cost]
  | @cons y s ih =>
    rw [cost_cons]
    exact one_le_mul_of_one_le_of_one_le (ih (fun a ha => hg _ (Multiset.mem_cons_of_mem ha)))
      (hg _ (Multiset.mem_cons_self _ _))

private lemma strip_step {a b u T w : ℝ}
    (hT : 0 ≤ T) (hw : 0 ≤ w) (heq : |x-y| * w = 2)
    (hp : |(x-y)*a + b| * (T*w) ≤ u) (hq : |b| * (T*w) ≤ u) :
    |a| * T ≤ u := by
  have hb := abs_add_le ((x-y)*a+b) (-b)
  rw [add_neg_cancel_right, abs_neg,abs_mul] at hb
  have hm := mul_le_mul_of_nonneg_right hb (mul_nonneg hT hw)
  linarith only [hp,hq,hm,congrArg (fun r : ℝ => r * |a| * T) heq]

private lemma strip_jet {T w : ℝ}
    (h : P = (X-C y)*Q+C e) (hT : 0 ≤ T) (hw : 0 ≤ w)
    (heq : |x-y| * w = 2) (hwc : w ≤ c)
    (he : |e| * (T*w) ≤ ε)
    (hp : ∀ i ≤ j, |(taylor x P).coeff i| * (T*w) ≤ ε * c^i) :
    |(taylor x Q).coeff j| * T ≤ ε * c^j := by
  induction j with
  | zero =>
    have h₀ := hp 0 le_rfl
    rw [jet_zero h,pow_zero,mul_one] at h₀
    rw [pow_zero,mul_one]
    exact strip_step hT hw heq h₀ he
  | succ j ih =>
    have hh := ih (fun i hi => hp i (by omega))
    have hs := hp _ le_rfl
    rw [jet_succ h,add_comm] at hs
    apply strip_step hT hw heq hs
    rw [← mul_assoc,pow_succ,← mul_assoc]
    exact mul_le_mul hh hwc hw (le_trans (mul_nonneg (abs_nonneg _) hT) hh)


/-- Weighted Taylor extrapolation. The smallness required at each node
depends on the product of its reciprocal distances to the other nodes. -/
theorem interpolate (s : Multiset ℝ) (ha : 0 ≤ A) (he : 0 ≤ ε)
    (hc : 1 ≤ c) (hsmall : ∀ a ∈ s, ∀ b ∈ s, 1 ≤ weight c a b ∧ weight c a b ≤ c)
    (hxy : ∀ y ∈ s, |x-y| ≤ 1/16)
    (hb : ∀ i, |(taylor x P).coeff i| ≤ A)
    (hp : ∀ z ∈ s, ∀ i < s.count z,
      |(taylor z P).coeff i| * cost c s z ≤ ε * c^i) :
    ∀ j, |(taylor x P).coeff j| ≤ 16^j * (2*ε + A*(1/4)^s.card) := by
  induction s using Multiset.strongInductionOn generalizing P A with
  | _ s ih =>
    by_cases hs : s = 0
    · intro j
      simp only [hs,Multiset.card_zero,pow_zero,mul_one]
      refine (hb j).trans ((show A ≤ 2*ε+A by linarith only [he]).trans ?_)
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    obtain ⟨y,hy,hmax⟩ := Multiset.exists_max_image (cost c s) hs
    obtain ⟨s,rfl⟩ : ∃ t, s = y ::ₘ t := ⟨_,(Multiset.cons_erase hy).symm⟩
    have hy' := hp y hy 0 (by simp)
    rw [taylor_coeff_zero,pow_zero,mul_one] at hy'
    have ht : |P.eval y| ≤ ε :=
      (le_mul_of_one_le_right (abs_nonneg _) (cost_ge fun b hb =>
        (hsmall _ hy b hb).1)).trans hy'
    rw [Multiset.card_cons]
    obtain ⟨Q,hQ⟩ := X_sub_C_dvd_sub_C_eval (p := P) (a := y)
    have h := sub_eq_iff_eq_add.mp hQ
    apply restore h (hxy _ hy) ha ht
    have hmem (z : ℝ) (hz : z ∈ s) : z ∈ y ::ₘ s := Multiset.mem_cons_of_mem hz
    apply ih s (Multiset.lt_cons_self _ _) (by positivity)
      (fun a ha b hb => hsmall a (hmem _ ha) b (hmem _ hb))
      (fun z hz => hxy z (hmem _ hz)) (bound_quotient h (hxy _ hy) ha hb)
    intro z hz i hi
    rcases eq_or_ne z y with rfl|hne
    · have ht' := hp _ hy (i+1) (by simpa)
      rw [jet_succ h,sub_self,zero_mul,add_zero,cost_cons,weight,if_pos rfl,
        ← mul_assoc,pow_succ,← mul_assoc] at ht'
      exact le_of_mul_le_mul_right ht' (zero_lt_one.trans_le hc)
    · have hw := hsmall _ (hmem _ hz) _ hy
      have heq : |z-y| * weight c z y = 2 := by
        rw [weight,if_neg hne,mul_div_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hne))]
      have hl := hmax _ (hmem _ hz)
      rw [cost_cons] at hl
      have hT := cost_ge (s := s) (c := c) (z := z)
        (fun b hh => (hsmall _ (hmem _ hz) b (hmem _ hh)).1)
      apply strip_jet h (zero_le_one.trans hT) (zero_le_one.trans hw.1) heq hw.2
        ((mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans hy')
      intro r hr
      simpa only [cost_cons] using hp z (hmem _ hz) r
        (by rw [Multiset.count_cons_of_ne hne]; omega)

end Bounds.Entropy.Arch
