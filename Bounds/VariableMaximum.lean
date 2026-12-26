import Bounds.AggregateRate

/-! A maximal estimate for the weighted family. It suffices to use a
finite submartingale inequality on the binary tree. The optimum at
level j can be extended by a single ordinary shortcut on either lift,
with exactly one up across the two children. -/

noncomputable section
namespace Bounds.Variable
open Density Aggregate Finset Real
open scoped Classical

variable {x a y u b z e : ℕ} {t w l R : ℝ}

theorem next_cost (ht : 0 ≤ t) (hw : 0 ≤ w)
    (s : Start w x a y) (p : Trace y u b z e) :
    cost t w x (b+1) ≤ a+(u:ℝ)+t*e + ((z%2:ℕ):ℝ) := by
  obtain ⟨z',q⟩ := ups_trace 1 z
  have he : ups 1 z = z%2 := by
    simp only [ups]
    split <;> omega
  have hh : Path w x (b+1) (a+(u+ups 1 z)) (e+0) := ⟨a,y,_,_,s,p.append q,rfl⟩
  have h := cost_le ht hw hh
  rw [he] at h
  push_cast at h
  linarith only [h]

theorem fair (ht : 0 ≤ t) (hw : 0 ≤ w) (x b : ℕ) :
    cost t w x (b+1) + cost t w (x+2^b) (b+1) ≤ 2*cost t w x b + 1 := by
  obtain ⟨n,e,⟨a,y,u,z,s,p,rfl⟩,he⟩ := attained t hw x b
  obtain ⟨i,z',f,q,hi,hf,_⟩ := Price.trim p
  have h₁ := next_cost ht hw s q.path
  have hs : Start w (x+2^b) a (y+2^b*3^a) := by
    unfold Start at s ⊢
    push_cast
    constructor <;> linarith only [s.1,s.2]
  have h₂ := next_cost ht hw hs (q.lift (3^a))
  have hh : (z'%2:ℕ) + (z'+3^i*3^a)%2 = 1 := by
    rw [←pow_add,Nat.add_mod,RelaxedCollatz.three_pow_odd]
    omega
  rw [he,Nat.cast_add]
  linarith only [h₁,h₂,Nat.cast_le (α:=ℝ) |>.mpr hi,
    mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hf) ht,
    show ((z'%2:ℕ):ℝ) + (((z'+3^i*3^a)%2:ℕ):ℝ) = 1 by exact_mod_cast hh]

theorem tangent (u v : ℝ) : exp u * (v-u+1) ≤ exp v := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (v-u)) (exp_pos u).le
  rwa [←exp_add,show u+(v-u) = v by ring] at h

theorem branch (ht : 0 ≤ t) (hw : 0 ≤ w) (hl : 0 < l) (x b : ℕ) :
    2*payoff t l w b x ≤ payoff t l w (b+1) x + payoff t l w (b+1) (x+2^b) := by
  let R := fun (n z : ℕ) => l*((n:ℝ)/2-cost t w z n)
  have h : 2*R b x ≤ R (b+1) x + R (b+1) (x+2^b) := by
    unfold R
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (fair ht hw x b) hl.le]
  change 2*exp (R b x) ≤ exp (R (b+1) x) + exp (R (b+1) (x+2^b))
  linarith only [mul_le_mul_of_nonneg_left h (exp_pos (R b x)).le,
    tangent (R b x) (R (b+1) x),tangent (R b x) (R (b+1) (x+2^b))]

def Reached (t l w R : ℝ) (b x : ℕ) :=
  ∃ j ≤ b, R ≤ payoff t l w j x

theorem reached_mod {y : ℕ} (ht : 0 ≤ t) (hw : 0 ≤ w) (h : x ≡ y [MOD 2^b]) :
    Reached t l w R b x ↔ Reached t l w R b y := by
  have he (j : ℕ) (hj : j ≤ b) : payoff t l w j x = payoff t l w j y := by
    have hm := h.of_dvd (pow_dvd_pow 2 hj)
    rw [payoff,payoff,cost_modEq ht hw hm]
  exact ⟨fun ⟨j,hj,r⟩ => ⟨j,hj,by rwa [←he j hj]⟩,
    fun ⟨j,hj,r⟩ => ⟨j,hj,by rwa [he j hj]⟩⟩

def excess (t l w R : ℝ) (b x : ℕ) :=
  if Reached t l w R b x then payoff t l w b x - R else 0

theorem excess_new (t l w R : ℝ) (b x : ℕ) (h : ¬ Reached t l w R b x) :
    0 ≤ excess t l w R (b+1) x := by
  unfold excess
  split
  next hp =>
    obtain ⟨j,hj,q⟩ := hp
    have h' : j = b+1 := by
      by_contra! hv
      exact h ⟨j,by omega,q⟩
    apply sub_nonneg.mpr
    rwa [←h']
  exact le_rfl

theorem excess_step (ht : 0 ≤ t) (hw : 0 ≤ w) (hl : 0 < l) (R : ℝ) (x b : ℕ) :
    2*excess t l w R b x ≤ excess t l w R (b+1) x + excess t l w R (b+1) (x+2^b) := by
  have hm : Reached t l w R b x ↔ Reached t l w R b (x+2^b) :=
    reached_mod ht hw (by simp [Nat.ModEq])
  have hr (x : ℕ) : Reached t l w R b x → Reached t l w R (b+1) x :=
    fun ⟨j,hj,h⟩ => ⟨j,by omega,h⟩
  by_cases h : Reached t l w R b x
  · rw [excess,if_pos h,excess,if_pos (hr _ h),excess,if_pos (hr _ (hm.mp h))]
    linarith only [branch ht hw hl x b]
  rw [excess,if_neg h,mul_zero]
  exact add_nonneg (excess_new _ _ _ _ _ _ h)
    (excess_new _ _ _ _ _ _ (mt hm.mpr h))

theorem excess_sum (ht : 0 ≤ t) (hw : 0 ≤ w) (hl : 0 < l) (R : ℝ) (b : ℕ) :
    0 ≤ ∑ x ∈ range (2^b), excess t l w R b x := by
  induction b with
  | zero =>
    refine sum_nonneg fun x _ => ?_
    unfold excess
    split
    next h =>
      obtain ⟨j,hj,h⟩ := h
      rw [Nat.eq_zero_of_le_zero hj] at h
      exact sub_nonneg.mpr h
    exact le_rfl
  | succ b ih =>
    rw [pow_succ,mul_two,sum_range_add]
    simp_rw [add_comm (2^b:ℕ)]
    rw [←sum_add_distrib]
    apply le_trans (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ih)
    rw [mul_sum]
    exact sum_le_sum (fun x _ => excess_step ht hw hl R x b)

theorem maximum (ht : 0 ≤ t) (hw : 0 ≤ w) (hl : 0 < l) (hR : 0 ≤ R) (b : ℕ) :
    mass (2^b) (Reached t l w R b) * R ≤ 2^b * avg b (payoff t l w b) := by
  rw [avg,mul_div_cancel₀ _ (by positivity)]
  apply le_trans (mass_tilt (fun i => payoff t l w b i - excess t l w R b i) ?_ ?_)
  · rw [sum_sub_distrib]
    exact sub_le_self _ (excess_sum ht hw hl R b)
  · intro i
    dsimp only
    unfold excess
    split
    next h =>
      linarith only [hR]
    simpa using (payoff_pos t l w b i).le
  intro i _ h
  dsimp only
  rw [excess,if_pos h]
  linarith

end Bounds.Variable
