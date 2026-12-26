import Bounds.VariableLower

/-!
# Uniform lower bounds to arbitrary intermediate targets

The first crossing argument for trajectories ending at 1 also bounds
the gain of every prefix. It suffices to replace the terminal log ratio
by log x minus log y at the initial crossing test.
-/

noncomputable section
namespace Bounds.Clock
open Real Density Finset Variable
open scoped Classical

variable {P K A E Q L : ℝ} {x y a b e N : ℕ}

def Ahead (C E : ℝ) (x : ℕ) : Prop :=
  ∃ a b y e, Trace x a b y e ∧ (e:ℝ) ≤ E ∧
    (a:ℝ)+b+rate*log y+C*√(E*log x) < rate*log x

theorem Ahead.limit (h : Ahead (10000*A) E x) (hA : 1≤A) : E < log x := by
  obtain ⟨a,b,y,e,p,_,hf⟩ := h
  by_contra! he
  have h₁ := log_nat_nonneg x
  have h₂ : log x ≤ √(E*log x) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul_of_nonneg_right he h₁
  linarith only [hf,Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) b,h₁,
    mul_nonneg rate_pos.le (log_nat_nonneg y),mul_le_mul_of_nonneg_right rate_le h₁,
    mul_le_mul hA h₂ h₁ (zero_le_one.trans hA)]

theorem net (p : Trace x a b y e) (hx : 0<x) :
    rate*log x ≤ (a:ℝ)+b+rate*log y+(1+rate*log 3)*((b:ℝ)/2-a) := by
  have h := log_le_log (mul_pos (slope_pos _ _) (Nat.cast_pos.mpr hx)) p.lower
  rw [log_mul (slope_pos _ _).ne' (by positivity),slope_log] at h
  have he := rate_eq
  unfold β at he
  linarith only [mul_le_mul_of_nonneg_left h rate_pos.le,congrArg (·*(b:ℝ)) he]

theorem Ahead.first (h : Ahead (10000*A) E x) (hA : 1≤A) (hE : 1≤E)
    (hx : 0<x) (h₁ : log x ≤ L) (h₂ : L ≤ 2*log x) :
    ∃ a b y e, First A E L x a b y e := by
  have hw : ∃ b, Witness A E L x b := by
    obtain ⟨a,b,y,e,p,he,hf⟩ := h
    have hA' : 0 ≤ A := zero_le_one.trans hA
    have hs := size_mono (zero_le_one.trans hE) (log_nat_nonneg x) h₂
    have hp := mul_nonneg hA' (show 0 ≤ size E (log x) from sqrt_nonneg _)
    have hq := mul_nonneg hA' (show 0 ≤ size E L from sqrt_nonneg _)
    change (a:ℝ)+b+rate*log y+10000*A*size E (log x) < rate*log x at hf
    refine ⟨b,a,y,e,p,he,?_,?_⟩
    · linarith only [hf,hp,mul_le_mul_of_nonneg_left hs hA',
        mul_le_mul_of_nonneg_left h₁ rate_pos.le,mul_nonneg rate_pos.le (log_nat_nonneg y)]
    apply (barrier_upper hA' E L (remain L b)).trans
    have h₃ : 1+rate*log 3 ≤ 61 := by
      linarith only [mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)) rate_pos.le,rate_le]
    have h₄ : 0 ≤ 1+rate*log 3 := by
      have := rate_pos
      have := log_pos (by norm_num : (1:ℝ)<3)
      positivity
    by_contra! hc
    linarith only [hf,hp,mul_le_mul_of_nonneg_left hs hA',net p hx,
      mul_le_mul_of_nonneg_left hc.le h₄,mul_le_mul_of_nonneg_right h₃ hq]
  obtain ⟨a,y,e,p,he,hf,hb⟩ := Nat.find_spec hw
  exact ⟨a,Nat.find hw,y,e,p,he,hf,hb,fun _ hj => Nat.find_min hw hj⟩

theorem Ahead.bulk (h : Ahead (10000*A) E x) (hA : 1≤A)
    (he : 1≤E) (hx : x < N) : 0<x ∧ E < log x ∧ log x ≤ log N := by
  have h₁ := h.limit hA
  have h₂ : 0<x := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,log_zero] at h₁
    linarith only [he,h₁]
  exact ⟨h₂,h₁,log_le_log (Nat.cast_pos.mpr h₂) (Nat.cast_le.mpr hx.le)⟩

theorem ahead_mass (p : Variable.Law P K) (hA : 1000000*coeff P K ≤ A)
    (N : ℕ) (hE : 1 ≤ E) :
    mass N (Ahead (10000*A) E) ≤ 50000*N*exp (-E) := by
  have hQ := coeff_pos p
  have ha : 1≤A := by linarith only [hQ,hA]
  by_cases h : ∃ x < N, Ahead (10000*A) E x
  · obtain ⟨x,hx,h⟩ := h
    obtain ⟨_,h₁,h₂⟩ := h.bulk ha hE hx
    have hN : 0 < N := by omega
    have hL := hE.trans (h₁.le.trans h₂)
    have h₃ := mass_first p hN rfl (zero_le_one.trans ha) hE
    have h₄ := mass_credit p hN rfl (zero_le_one.trans ha) hE hL
    refine le_trans (mass_mono le_rfl ?_) ((mass_or ..).trans
      ((add_le_add (mass_small_log hN E) ((mass_or ..).trans (add_le_add h₃ h₄))).trans ?_))
    · intro y hy h'
      obtain ⟨hp,he,hs⟩ := h'.bulk ha hE hy
      rcases le_total (log N) (2*log y) with ht|ht
      · right
        obtain ⟨a,b,z,e,q⟩ := h'.first ha hE hp hs ht
        rcases le_or_gt (b:ℝ) (log N/4) with hb|hb
        · exact .inl (q.early hQ hA hE hL hp hb)
        exact .inr (q.credit hQ hA hE hL hp hb)
      exact .inl ⟨hp,by linarith only [ht,he]⟩
    linarith only [show 0 ≤ N*exp (-E) by positivity]
  rw [mass_zero (fun _ hx q => h ⟨_,hx,q⟩)]
  positivity

/-- Simultaneous in time, endpoint, and exception count. -/
theorem prefixes : ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) (u : ℝ), 1≤u →
    mass N (fun x => ∃ a b y e, Trace x a b y e ∧
      (a:ℝ)+b+rate*log y+C*√((u+e)*log x) < rate*log x) ≤ 100000*N*exp (-u) := by
  obtain ⟨P,K,p⟩ := Variable.law
  let A := 1000000*coeff P K
  have ha : 1 ≤ A := by
    unfold A
    linarith only [coeff_pos p]
  refine ⟨10000*A,by linarith only [ha],?_⟩
  intro N u hu
  let m := ⌈log (N:ℝ)⌉₊
  apply le_trans (mass_union (H:=m) (fun e => Ahead (10000*A) (u+e)) ?_)
  · calc
      _ ≤ ∑ e ∈ range m, 50000*N*exp (-(u+e:ℝ)) :=
        sum_le_sum (fun e _ => ahead_mass p le_rfl N
          (hu.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))))
      _ = (50000*N*exp (-u))*∑ e ∈ range m, exp (-(e:ℝ)) := by
        rw [mul_sum]
        simp_rw [neg_add,exp_add,mul_assoc]
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left (geometric m)
          (show 0 ≤ 50000*N*exp (-u) by positivity)]
  intro x hx h
  obtain ⟨a,b,y,e,q,h⟩ := h
  have h' : Ahead (10000*A) (u+e) x :=
    ⟨a,b,y,e,q,le_add_of_nonneg_left (zero_le_one.trans hu),h⟩
  have hE : 1 ≤ u+e := hu.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  obtain ⟨_,h₁,h₂⟩ := h'.bulk ha hE hx
  exact ⟨e,Nat.lt_ceil.mpr (by linarith only [h₁,h₂,hu]),h'⟩

#print axioms prefixes
end Bounds.Clock
