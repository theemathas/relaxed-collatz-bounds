import Bounds.RejoinGate

/-! Two opposite continuations of every prescribed binary suffix.
The hard continuation keeps all endpoint competitors strictly below
a common multiple, at all horizons in the continuation. -/
noncomputable section
namespace Bounds.Steer
open Density RelaxedCollatz Speed Finset

variable {x y z a b i j m n : ℕ}

lemma align (g a n : ℕ) : ∃ j < 2^n, 2^n ∣ g+3^a*j := by
  let f := fun x : ℕ => if 2^n ∣ x then (1:ℝ) else 0
  have hf : ∀ x, f (x%2^n) = f x := by
    intro x
    simp [f,Nat.dvd_iff_mod_eq_zero]
  have hs := sum_odd f hf g (3^a) (by rw [Nat.pow_mod];simp)
  have hp : 0 < ∑ i ∈ range (2^n), f i :=
    sum_pos' (fun _ _ => by unfold f; split <;> norm_num) ⟨0,by simp,by simp [f]⟩
  by_contra! h
  have he : (∑ j ∈ range (2^n), f (g+3^a*j)) = 0 :=
    sum_eq_zero fun j hj => if_neg (h j (mem_range.mp hj))
  exact hp.ne' (hs.symm.trans he)

lemma pure (n j : ℕ) : Runs (2^n*j) 0 n j := by
  induction n with
  | zero => simpa using Runs.nil j
  | succ _ ih => rw [pow_succ',mul_assoc];exact .down ih

lemma flat (i x n : ℕ) : ∃ j < 2^n, best (i+n) (x+2^i*j) ≤ best i x := by
  obtain ⟨y,p⟩ := best_run i x
  obtain ⟨j,hj,r,rq⟩ := align y (best i x) n
  refine ⟨j,hj,?_⟩
  have w := runs_plus p j
  rw [rq] at w
  simpa using best_le (w.append (pure n r))

lemma sep (p : Runs x a b y) (hd : 2^b ∣ z) (hl : x < z) :
    2^b ≤ 3^a*(z-x) := by
  induction p generalizing z with
  | nil => simp;omega
  | @up x y a b p ih =>
    have he := ih (z:=3*z) (dvd_mul_of_dvd_right hd _) (by omega)
    rw [pow_succ,mul_assoc]
    exact he.trans (Nat.mul_le_mul_left _ (by omega))
  | @down x y a b p ih =>
    rw [pow_succ'] at hd ⊢
    obtain ⟨r,rfl⟩ := hd
    rw [mul_assoc] at hl ⊢
    have he := Nat.mul_le_mul_left 2 (ih (z:=2^b*r) (dvd_mul_right ..) (by omega))
    rwa [← Nat.mul_sub, mul_left_comm (3^a) 2]

def Narrow (K : ℕ) : Prop :=
  ∀ i x u y r z : ℕ, Runs x (best i x) i u → Runs x (best i x+r) i y →
    z = 3^r*(u+K+1) → y < z ∧ z-y ≤ 3^r*(2*K+1)

lemma narrow : ∃ K, Narrow K := by
  obtain ⟨K,h⟩ := Rejoin.cap
  refine ⟨K,?_⟩
  intro i x u y r z p q hz
  subst z
  have h₁ := h i x _ _ q
  have h₂ := h i x _ _ p
  rw [Nat.add_sub_cancel_left] at h₁
  rw [Nat.sub_self,pow_zero,one_mul] at h₂
  have h₃ := value_le q
  rw [value,pow_add,mul_comm (3 ^ best i x : ℚ),mul_assoc,mul_div_assoc] at h₃
  have h₄ := value_le p
  have he : (y:ℚ) ≤ 3^r*(u+K:ℚ) :=
    h₁.trans (by gcongr)
  have he' : (3:ℚ)^r*(u+K+1:ℚ) ≤ y+3^r*(2*K+1:ℚ) := by
    have hu := mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℚ) ≤ 3^r)
    unfold value at *
    linarith only [h₃,hu]
  have hh : y ≤ 3^r*(u+K) := by exact_mod_cast he
  refine ⟨hh.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)),?_⟩
  rw [Nat.sub_le_iff_le_add,Nat.add_comm (3^r*(2*K+1))]
  exact_mod_cast he'

theorem hard {K : ℕ} (h : Narrow K) (i x n : ℕ) :
    ∃ j < 2^n, ∀ k ≤ n, 2^k ≤ 3^(best (i+k) (x+2^i*j)-best i x)*(2*K+1) := by
  obtain ⟨u,w⟩ := best_run i x
  obtain ⟨j,hj,hd⟩ := align (u+K+1) (best i x) n
  refine ⟨j,hj,?_⟩
  intro k hk
  let X := x+2^i*j
  let U := u+3^best i x*j
  have hp : Runs X (best i X) i U := by
    unfold X U
    rw [best_shift]
    exact runs_plus w j
  obtain ⟨v,q⟩ := best_run (i+k) X
  obtain ⟨a,b,y,p,r,he⟩ := split_down q (Nat.le_add_right i k)
  rw [Nat.add_sub_cancel_left] at r
  have ha := best_le p
  let t := a-best i X
  have ht : best i X+t=a := Nat.add_sub_of_le ha
  rw [←ht] at p
  let Z := 3^t*(U+K+1)
  obtain ⟨hl,hu⟩ := h i X U y t Z hp p rfl
  have hz : 2^k ∣ Z := by
    apply dvd_mul_of_dvd_right
    unfold U
    rw [show u+3^best i x*j+K+1 = u+K+1+3^best i x*j by omega]
    exact dvd_trans (pow_dvd_pow _ hk) hd
  have hs := (sep r hz hl).trans (Nat.mul_le_mul_left (3^b) hu)
  rw [←mul_assoc,←pow_add] at hs
  have hx : best i X = best i x := best_shift ..
  have hh : best (i+k) X-best i x = b+t := by omega
  change 2^k ≤ 3^(best (i+k) X-best i x)*(2*K+1)
  rwa [hh]

end Bounds.Steer
