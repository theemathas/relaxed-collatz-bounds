import Bounds.Horizon
import Bounds.Offset
import Bounds.SpeedRecordRestart
import Bounds.Lower

/-! A first passage relative to the optimum at the conditioning
horizon. The offset before the split has a uniform bound. The estimate
after it pays for the actual number of ups to the crossing. -/
noncomputable section
namespace Bounds.Rejoin
open RelaxedCollatz Density Speed

variable {n i d x t a b y : ℕ}

def Gate (n t : ℕ) (X : ℚ) (E : ℕ) : Prop :=
  ∃ k p y : ℕ, k ≤ n ∧ p ≤ t ∧
    1 ≤ ratio p k ∧ ratio p k ≤ 2 ∧ X ≤ ratio p k*y ∧
    ratio p k*y ≤ X+E ∧ (0 < p → y%3 ≠ 0) ∧ best (n-k) y ≤ t-p

lemma cap : ∃ K : ℕ, ∀ i x a y, Runs x a i y →
    (y:ℚ) ≤ 3^(a-best i x) * (value x (best i x) i + K) := by
  obtain ⟨K,hK⟩ := offset_bound
  obtain ⟨ρ,hρ,h⟩ := Horizon.small
  obtain ⟨J,hJ⟩ := exists_nat_gt ((K:ℚ)/ρ)
  suffices hpos : ∀ i x a y, 0 < x → Runs x a i y →
      (y:ℚ) ≤ 3^(a-best i x) * (value x (best i x) i + J) by
    refine ⟨J,?_⟩
    intro i x a y p
    have hw := hpos _ _ _ _ (by positivity) (runs_plus p 1)
    rw [best_shift] at hw
    have ha := best_le p
    unfold value at *
    push_cast at hw
    have he : (3:ℚ)^a = 3^(a-best i x)*3^(best i x) := by
      rw [←pow_add,Nat.sub_add_cancel ha]
    rw [he] at hw
    field_simp at hw ⊢
    linarith only [hw]
  intro i x a y hx p
  let A := best i x
  let R := ratio A i
  have hr : 0 < R := ratio_pos ..
  have ceil : ∀ u v w, Runs x u v w → v ≤ i → ratio u v ≤ R/ρ := by
    intro u v w q hv
    obtain ⟨z,q'⟩ := best_run (i-v) w
    have hq := q.append q'
    rw [Nat.add_sub_of_le hv] at hq
    rw [le_div_iff₀ hρ]
    apply le_trans (mul_le_mul_of_nonneg_left (Horizon.rat (i-v) w hρ h) (ratio_pos u v).le)
    rw [←ratio_append,Nat.add_sub_of_le hv]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (best_le hq))
  have hu := hK _ _ _ hx ceil _ _ _ p le_rfl
  have hh := mul_le_mul_of_nonneg_right hJ.le hr.le
  have hv : ratio a i*y ≤ x+R*J := by
    rw [div_mul_eq_mul_div] at hh
    rw [←mul_div_assoc] at hu
    linarith only [hh,hu]
  have ha : A ≤ a := best_le p
  change (y:ℚ) ≤ 3^(a-A)*(value x A i+J)
  have he : (3:ℚ)^a = 3^(a-A)*3^A := by rw [←pow_add,Nat.sub_add_cancel ha]
  unfold value
  unfold R ratio at hv
  rw [he] at hv
  field_simp at hv ⊢
  linarith only [hv]

lemma crossing {r : ℕ} (p : Runs x a b y) (h : 3^(r+a) ≤ 2^b) :
    ∃ j k z l, j ≤ a ∧ k ≤ b ∧ Runs x j k z ∧ Runs z l (b-k) y ∧
      j+l=a ∧ 1 ≤ ratio (r+j) k ∧ ratio (r+j) k ≤ 2 ∧
      (z:ℚ) ≤ (3:ℚ)^j*x/2^k + j := by
  by_cases hr : r = 0
  · exact ⟨0,0,x,a,by omega,by omega,.nil _,p,by omega,by norm_num [ratio,hr],
      by norm_num [ratio,hr],by simp⟩
  obtain ⟨e,q⟩ := trace_of_runs p
  have ht : (1:ℝ)/3^r < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by norm_num) hr
  have hu : slope a b ≤ 1/3^r := by
    rw [slope,div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add,add_comm]
    exact_mod_cast h
  obtain ⟨j,k,z,_,l,m,g,r₁,r₂,ha,hb,_,hl,hh⟩ := q.first ht hu
  refine ⟨j,k,z,l,by omega,by omega,r₁.path.runs,by rw [show b-k=m by omega];exact r₂.runs,
    ha.symm,?_,?_,?_⟩
  · rw [slope,div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add,add_comm] at hh
    rw [ratio,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hh
  · rw [slope,←mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,
      mul_assoc,←pow_add,add_comm j] at hl
    rw [ratio,div_le_iff₀ (by positivity)]
    exact_mod_cast hl.le
  · apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    rw [mul_div_right_comm]
    exact r₁.upper

lemma compose {A j k r K : ℕ} (p : Runs x (A+r) i y)
    (h₁ : (y:ℚ) ≤ 3^r * (value x A i + K))
    (h₂ : ratio (r+j) k ≤ 2) {z : ℕ} (q : Runs y j k z)
    (h₃ : (z:ℚ) ≤ (3:ℚ)^j*y/2^k + j) :
    value x A i ≤ ratio (r+j) k*z ∧
    ratio (r+j) k*z ≤ value x A i + (K:ℚ)+2*j := by
  have he : ratio (r+j) k * ((3:ℚ)^j * y / 2^k) = y/3^r := by
    unfold ratio
    rw [pow_add];field_simp
  have h₀ := value_le p
  rw [value,pow_add,mul_right_comm,mul_div_right_comm] at h₀
  constructor
  · apply le_trans (b:=(y:ℚ)/3^r)
    · rwa [le_div_iff₀ (by positivity)]
    rw [←he]
    exact mul_le_mul_of_nonneg_left (value_le q) (ratio_pos ..).le
  have hw := mul_le_mul_of_nonneg_left h₃ (ratio_pos (r+j) k).le
  rw [mul_add,he] at hw
  linarith only [hw,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℚ) j),
    (div_le_iff₀' (by positivity)).mpr h₁]

theorem gates : ∃ K : ℕ, ∀ x i n t, 3^t ≤ 2^n →
    best (i+n) x ≤ best i x+t →
    Gate n t (value x (best i x) i) (K+2*n) := by
  obtain ⟨K,hK⟩ := cap
  refine ⟨K,?_⟩
  intro x i n t ht h
  have htn : t ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left (by decide : 2≤3) _).trans ht)
  let A := best i x
  obtain ⟨z,w⟩ := best_run (i+n) x
  obtain ⟨a,b,y,p,q,ha⟩ := split_down w (Nat.le_add_right i n)
  rw [Nat.add_sub_cancel_left] at q
  have hA : A ≤ a := best_le p
  let r := a-A
  have he : A+r=a := Nat.add_sub_of_le hA
  have ht' : r+b ≤ t := by change _ ≤ A+t at h;omega
  have hu := (Nat.pow_le_pow_right (by decide : 0 < 3) ht').trans ht
  obtain ⟨j,k,u,l,hj,hk,p',q',e,hl,hh,h₃⟩ := crossing q hu
  have h₁ := hK _ _ _ _ p
  rw [←he] at p
  obtain ⟨h₄,h₅⟩ := compose p h₁ hh p' h₃
  refine ⟨k,r+j,u,hk,by omega,hl,hh,h₄,?_,?_,(best_le q').trans (by omega)⟩
  · push_cast
    linarith only [h₅,show (j:ℚ) ≤ n by exact_mod_cast
      (show j ≤ n by omega)]
  · intro hp
    exact above (p.append p') (by omega)

end Bounds.Rejoin
