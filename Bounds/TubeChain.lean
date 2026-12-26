import Bounds.BasinMean

/-! Uniformly many extensions with bounded discrepancy at every prefix.
We use an absolute tolerance within each block and an error in [-1,0]
at its endpoint. -/
noncomputable section
namespace Bounds.Tube
open Density BasinMean Real Filter Finset
open scoped Classical

variable {i d x y b h n m k : ℕ} {p r e W : ℝ}

def delta (p : ℝ) (i d k x : ℕ) := (BasinMean.count i k d x:ℝ)-p*k

def inside (p W e : ℝ) (i d n x : ℕ) : Prop :=
  ∀ k ≤ n, |e+delta p i d k x| ≤ W

lemma short (hp : 0≤p) (hp' : p≤1) (he : -1≤e) (he' : e≤0) (hk : k ≤ m) :
    |e+delta p i d k x| ≤ m+1 := by
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (count_bound i k d x)
  have hm := Nat.cast_le (α:=ℝ) |>.mpr hk
  have hn := Nat.cast_nonneg (α:=ℝ) k
  unfold delta
  rw [abs_le]
  constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) (BasinMean.count i k d x)]

lemma append (p : ℝ) (i d m k x y : ℕ) :
    delta p i d (m+k) (x+2^m*y) =
      delta p i d m x + delta p (i+m) (d+2^i*x) k y := by
  have h₁ := count_add i (m+k) d (x+2^m*y)
  have h₂ := count_add (i+m) k (d+2^i*x) y
  rw [← Nat.add_assoc, show d+2^i*(x+2^m*y)=d+2^i*x+2^(i+m)*y by rw [pow_add];ring] at h₁
  have h₃ := count_add i m d x
  have hu : BasinMean.count i (m+k) d (x+2^m*y) =
      BasinMean.count i m d x + BasinMean.count (i+m) k (d+2^i*x) y := by omega
  unfold delta
  rw [hu]
  push_cast
  ring

lemma grow (hd : d < 2^i) (hx : x < 2^m) : d+2^i*x < 2^(i+m) := by
  rw [pow_add]
  calc d+2^i*x < 2^i*(x+1) := by rw [Nat.mul_succ];omega
       _ ≤ 2^i*2^m := Nat.mul_le_mul_left _ hx

lemma many {P : ℕ → Prop} {Q : ℕ → Prop} {A B : ℝ}
    (hb : 0 ≤ B) (hp : A ≤ mass (2^m) P)
    (hq : ∀ x < 2^m, P x → B ≤ mass (2^n) (fun y => Q (x+2^m*y))) :
    A*B ≤ mass (2^(m+n)) Q := by
  apply le_trans (mul_le_mul_of_nonneg_right hp hb)
  rw [mass_eq,mass_eq,pow_add,sum_chunk,sum_mul]
  refine sum_le_sum fun x hx => ?_
  by_cases h : P x
  · rw [if_pos h,one_mul]
    simpa only [mass_eq] using hq x (mem_range.mp hx) h
  rw [if_neg h,zero_mul]
  exact sum_nonneg (fun _ _ => by split <;> norm_num)

def Block (p r : ℝ) (m : ℕ) : Prop :=
  ∀ i d : ℕ, d<2^i → ∀ e : ℝ, -1≤e → e≤0 →
    2^m*exp (m*r) ≤ mass (2^m) (fun x => -1 ≤ e+delta p i d m x ∧ e+delta p i d m x ≤ 0)

lemma chain (hp : 0≤p) (hp' : p≤1) (hr : r≤0) (hm : 0<m) (hb : Block p r m)
    (hd : d < 2^i) (he : -1 ≤ e) (he' : e ≤ 0) (n : ℕ) :
    (2:ℝ)^n*exp (n*r) ≤ mass (2^n) (inside p (m+1) e i d n) := by
  induction n using Nat.strong_induction_on generalizing i d e with
  | h n ih =>
    rcases lt_or_ge n m with hn|hn
    · have ht : ∀ x, inside p (m+1) e i d n x :=
        fun x k hk => short hp hp' he he' (hk.trans hn.le)
      have ha : exp (n*r) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
        (Nat.cast_nonneg _) hr)
      apply le_trans (mul_le_of_le_one_right (by positivity) ha)
      simp [mass_eq,ht]
    set s := n-m
    have hs : s < n := by omega
    have hn' : n = m+s := by omega
    rw [hn',pow_add,Nat.cast_add,add_mul,exp_add,mul_mul_mul_comm]
    refine many (by positivity) (hb i d hd e he he') ?_
    intro x hx h
    apply le_trans (ih s hs (grow hd hx) h.1 h.2)
    apply mass_mono le_rfl
    intro y _ hy k hk
    rcases le_total k m with hl|hl
    · exact short hp hp' he he' hl
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [append,←add_assoc]
    exact hy a (by omega)

end Bounds.Tube
