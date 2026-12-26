import Bounds.LadderTally

/-!
# The operation counts of the entire policy, including the final suffix

The suffix can be chosen in any time-minimizing way. There is no
restriction on how ties between such suffixes are settled.
-/

noncomputable section
namespace Bounds.Tally
open Real Density Plan Variable Finset
open scoped Classical

variable {U D : ℕ → ℕ} {R x i j : ℕ} {C : ℝ}

def Play (R x U D : ℕ) :=
  ∃ a b i j e, Trace x a b (halt R x) 0 ∧ a+b=clock R x ∧
    Trace (halt R x) i j 1 e ∧ i+j=last R x ∧ U=a+i ∧ D=b+j

def Played (R : ℕ) (U D : ℕ → ℕ) := U 0=0 ∧ D 0=0 ∧ ∀ x, 0<x → Play R x (U x) (D x)

theorem exists_play (R : ℕ) : ∃ U D, Played R U D := by
  have hh (x : ℕ) : ∃ a b, (x=0 → a=0 ∧ b=0) ∧ (0<x → Play R x a b) := by
    rcases Nat.eq_zero_or_pos x with hx|hx
    · exact ⟨0,0,by simp,by omega⟩
    obtain ⟨a,b,i,j,e,p,h,q,h'⟩ := realize R hx
    exact ⟨a+i,b+j,fun h => (hx.ne' h).elim,fun _ => ⟨_,_,_,_,_,p,h,q,h',rfl,rfl⟩⟩
  choose U D h using hh
  exact ⟨U,D,((h 0).1 rfl).1,((h 0).1 rfl).2,fun x => (h x).2⟩

theorem Played.sum (p : Played R U D) (x : ℕ) : U x+D x=duration R x := by
  rcases Nat.eq_zero_or_pos x with h|h
  · subst x
    have h₁ : score R 0=0 := Nat.eq_zero_of_le_zero (by simpa using now R 0)
    have h₂ := value R 0
    have ht : clock R 0=0 := by omega
    simp [duration,last,halt,ht,p.1,p.2.1,tau]
  obtain ⟨_,_,_,_,_,_,h₁,_,h₂,h₃,h₄⟩ := p.2.2 x h
  unfold duration
  omega

theorem overhead (hr : 1≤R) (x : ℕ) :
    log (halt R x) ≤ (score R x:ℝ)-clock R x+2 := by
  let y := halt R x
  rcases Nat.eq_zero_or_pos y with h|h
  · change log y ≤ _
    rw [h,Nat.cast_zero,log_zero]
    have hc : clock R x ≤ score R x := (Nat.le_add_right ..).trans_eq (value R x)
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr hc]
  have h₁ : (y:ℝ) ≤ 2^(Nat.log 2 y+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) y).le
  have h₂ := log_le_log (Nat.cast_pos.mpr h) h₁
  rw [log_pow,Nat.cast_add,Nat.cast_one] at h₂
  have h₃ : log y ≤ (Nat.log 2 y:ℝ)+1 := h₂.trans
    (mul_le_of_le_one_right (by positivity) Clock.log2_bounds.2)
  have h₄ : clock R x+(Nat.log 2 y)^2 ≤ score R x :=
    (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hr) _).trans_eq (value R x)
  have h₅ : (clock R x:ℝ)+(Nat.log 2 y:ℝ)^2 ≤ score R x := by exact_mod_cast h₄
  change log y ≤ _
  linarith only [h₃,h₅,sq_nonneg ((Nat.log 2 y:ℝ)-1/2)]

def residual (U D : ℕ → ℕ) (x : ℕ) :=
  U x*log 3 - D x*log 2 + log x

theorem Played.control (p : Played R U D) (hr : 1≤R) (x : ℕ) :
    |residual U D x| ≤
      2*K R + 2 + ((score R x:ℝ)-clock R x)+2*last R x := by
  have hk : 0 ≤ K R := by unfold K; positivity
  rcases Nat.eq_zero_or_pos x with hx|hx
  · subst x
    have hc : clock R 0 ≤ score R 0 := (Nat.le_add_right ..).trans_eq (value R 0)
    simp only [residual,p.1,p.2.1,Nat.cast_zero,log_zero,zero_mul,sub_zero,add_zero,abs_zero]
    linarith only [hk,Nat.cast_le (α:=ℝ) |>.mpr hc,Nat.cast_nonneg (α:=ℝ) (last R 0)]
  obtain ⟨a,b,i,j,e,q,h,_,h₁,h₂,h₃⟩ := p.2.2 x hx
  have hu : a+b+score R (halt R x) = score R x := by
    rw [h]
    exact (optimal (R:=R) (x:=x) le_rfl).symm
  have hh := position q hx hu.le
  rw [show (6:ℝ)=2*3 by norm_num,log_mul (by norm_num) (by norm_num),Nat.cast_add] at hh
  have hi := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3))
    (Nat.cast_nonneg (α:=ℝ) i)
  have hj := mul_le_mul_of_nonneg_left Clock.log2_bounds.2 (Nat.cast_nonneg (α:=ℝ) j)
  rw [residual,h₂,h₃,←h₁,Nat.cast_add,Nat.cast_add,Nat.cast_add]
  apply abs_le.mpr
  constructor <;> linarith only [overhead hr x,(abs_le.mp hh).1,(abs_le.mp hh).2,hi,hj,
    mul_nonneg (Nat.cast_nonneg i) (log_nonneg (by norm_num : (1:ℝ)≤3)),
    mul_nonneg (Nat.cast_nonneg j) (log_nonneg (by norm_num : (1:ℝ)≤2)),
    Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]

theorem mean_bound (hr : 1≤R) (hp : Policy R C) (hc : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ U D, Played R U D → ∀ N : ℕ,
      (∑ i ∈ range N, |residual U D i|) ≤ N*K := by
  obtain ⟨M,hm,h⟩ := Plan.all R hr
  refine ⟨2*K R + 2 + M+3*C,by unfold K;positivity,?_⟩
  intro U D p N
  apply (sum_le_sum (s:=range N) fun i _ => p.control hr i).trans
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    sum_sub_distrib,←mul_sum]
  have hh := (abs_le.mp (h N)).2
  unfold total at hh
  linarith only [hh,(abs_le.mp (hp N).1).1,(hp N).2.2]

#print axioms mean_bound
end Bounds.Tally
