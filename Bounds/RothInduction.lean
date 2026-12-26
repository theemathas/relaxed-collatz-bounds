import Bounds.RothSlice
import Bounds.RothRecover
import Bounds.RidoutMultiplicity
import Mathlib.Tactic.Linarith

/-! The induction step for the index theorem. A single height parameter
pays both for the coefficient size and for the sum of the degrees.
It grows by at most five times the rank at each step. -/
noncomputable section
namespace Bounds.Roth
open Finset Ridout Real
open scoped Classical

def Strong (n : ℕ) (ε : ℝ) (K : ℕ) : Prop :=
  ∀ (d : Fin n → ℕ) (x : Fin n → ℚ) (c : Box d → ℤ) (H : ℝ),
    1+(∑ i, (d i:ℝ)) ≤ H →
    (∀ i, 0 < d i) → (∀ i j, i < j → K*d j ≤ d i) →
    (∀ i, x i ≠ 0) → (∀ i, (K:ℝ)*H ≤ d i * log (x i).den) →
    c ≠ 0 → (∀ v, |(c v:ℝ)| ≤ exp H) →
    ∃ j, (∀ i, (j i:ℝ) ≤ ε*d i) ∧ value c j x ≠ 0

variable {n r D K L : ℕ} {d : Fin (n+1) → ℕ} {δ ε H : ℝ}

theorem one {x : ℚ} (hx : x ≠ 0) (hp : 0 < H)
    (hh : H ≤ δ*(D:ℝ)*log x.den)
    (g : Fin (D+1) → ℤ) (hg : g ≠ 0) (hb : ∀ b, |(g b:ℝ)| ≤ exp H) :
    ∃ j : ℕ, (j:ℝ) ≤ δ*D ∧ (∑ a, (g a:ℚ)*Nat.choose a.val j*x^a.val) ≠ 0 := by
  have hd := log_natCast_nonneg x.den
  have hv : 0 < log (x.den:ℝ) := hd.lt_of_ne (by
    intro h
    rw [← h,mul_zero] at hh
    exact hp.not_ge hh)
  by_contra! h
  obtain ⟨b,hb'⟩ := multiplicity (k:=⌊δ*D⌋₊+1) hx hg
    (fun j hj => h j ((Nat.cast_le.mpr (Nat.le_of_lt_succ hj)).trans
      (Nat.floor_le (by
        apply nonneg_of_mul_nonneg_left (hp.le.trans hh) hv))))
  have ht : (x.den:ℝ)^(⌊δ*D⌋₊+1) ≤ exp H := by
    have h₁ := hb b
    rw [← Int.cast_abs,← Nat.cast_natAbs] at h₁
    exact le_trans (by exact_mod_cast hb') h₁
  have hx' : (0:ℝ) < x.den := by exact_mod_cast x.den_pos
  rw [← log_le_iff_le_exp (by positivity),log_pow,Nat.cast_add,Nat.cast_one] at ht
  exact (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hv).not_ge (ht.trans hh)

private def down (r : ℕ) (d : Fin (n+1) → ℕ) (i : Fin n) := r*d i.castSucc

private lemma shrink (ih : Strong n δ L)
    (hr : 0 < r) (hk : 5*L ≤ K) (hh : 1+(∑ i, (d i:ℝ)) ≤ H)
    (hd : ∀ i, 0 < d i) (hs : ∀ i j, i < j → K*d j ≤ d i)
    (x : Fin (n+1) → ℚ) (hx : ∀ i, x i ≠ 0)
    (ht : ∀ i, (K:ℝ)*H ≤ d i*log (x i).den)
    (f : Box (down r d) → ℤ) (hf : f ≠ 0)
    (hb : ∀ a, |(f a:ℝ)| ≤ exp (5*r*H)) :
    ∃ j : Fin n → ℕ, (∀ i, (j i:ℝ) ≤ δ*r*d i.castSucc) ∧
      value f j (fun i => x i.castSucc) ≠ 0 := by
  have hp : 1 ≤ H := le_trans (by simp; positivity) hh
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hb₁ : 1+(∑ i,(down r d i:ℝ)) ≤ 5*r*H := by
    simp only [down,Nat.cast_mul,← mul_sum]
    rw [Fin.sum_univ_castSucc] at hh
    have hh' : 1+(∑ i : Fin n,(d i.castSucc:ℝ)) ≤ H :=
      by linarith only [hh,Nat.cast_nonneg (α:=ℝ) (d (Fin.last n))]
    linarith only [hr',mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg r),
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) r)]
  have hb₂ (i j : Fin n) (h : i < j) : L * down r d j ≤ down r d i := by
    rw [down,down,mul_left_comm]
    apply Nat.mul_le_mul_left
    exact le_trans (Nat.mul_le_mul_right _ (by omega : L ≤ K))
      (hs _ _ (Fin.castSucc_lt_castSucc_iff.mpr h))
  have hb₃ (i : Fin n) :
      (L:ℝ)*(5*r*H) ≤ down r d i * log (x i.castSucc).den := by
    rw [down,Nat.cast_mul]
    have he : 5*(L:ℝ) ≤ K := by exact_mod_cast hk
    have hu := (mul_le_mul_of_nonneg_right he (by linarith only [hp] : 0 ≤ H)).trans
      (ht i.castSucc)
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg r)]
  obtain ⟨j,hj,hj'⟩ := ih _ _ _ _ hb₁ (fun i => Nat.mul_pos hr (hd _))
    hb₂ (fun i => hx i.castSucc) hb₃ hf hb
  exact ⟨j,fun i => by simpa only [down,Nat.cast_mul,mul_assoc] using hj i,hj'⟩

lemma combine {j : Fin r → Fin n → ℕ} {c : Box d → ℤ} {x : Fin (n+1) → ℚ}
    (ih : Strong n δ L)
    (hr : 0 < r) (hk : 5*L ≤ K) (hk' : 5 ≤ δ*K)
    (hh : 1+(∑ i, (d i:ℝ)) ≤ H) (hd : ∀ i, 0 < d i)
    (hs : ∀ i j, i < j → K*d j ≤ d i) (hx : ∀ i, x i ≠ 0)
    (ht : ∀ i, (K:ℝ)*H ≤ d i*log (x i).den)
    (hsep : separated (coeff c j) first last)
    (hb : (∑ t, |(coeff c j t:ℝ)|) ≤ exp (r * (H+4*(1+∑ i, (d i:ℝ))))) :
    ∃ a, jet c j a x ≠ 0 ∧ ∀ i, (a i:ℝ) ≤ δ*r*d i := by
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hh
  let D := r*d (Fin.last n)
  have hb' : (∑ t, |(coeff c j t:ℝ)|) ≤ exp (5*r*H) := hb.trans <| exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg r)])
  have hu (t : Term d r) (i : Fin n) : first t i ≤ down r d i := by
    simpa [down,first] using sum_le_sum (s:=univ) (fun (k : Fin r) _ =>
      Nat.le_of_lt_succ (t.2 k i.castSucc).isLt)
  have hv (t : Term d r) : last t ≤ D := by
    simpa [D,last] using sum_le_sum (s:=univ) (fun (k : Fin r) _ =>
      Nat.le_of_lt_succ (t.2 k (Fin.last n)).isLt)
  obtain ⟨f,g,hf,hg,hf',hg',hk₁⟩ := slices hu hv hb' hsep
  obtain ⟨a,ha,ha'⟩ := shrink ih hr hk hh hd hs x hx ht f hf hf'
  have hδ : 0 < δ := pos_of_mul_pos_left (by linarith only [hk'] : 0 < δ*K) (by positivity)
  have hy : 5*r*H ≤ δ*(D:ℝ)*log (x (Fin.last n)).den := by
    rw [show (D:ℝ) = (r:ℝ)*d (Fin.last n) by simp [D]]
    have hu : 5*H ≤ δ*(d (Fin.last n)*log (x (Fin.last n)).den) :=
      (mul_le_mul_of_nonneg_right hk' hp.le).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (ht (Fin.last n)) hδ.le)
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg r)]
  obtain ⟨b,hb,hb'⟩ := one (hx (Fin.last n)) (by positivity) hy g hg hg'
  refine ⟨Fin.snoc a b,?_,fun i => ?_⟩
  · let w (i : Fin n) (m : ℕ) := (Nat.choose m (a i):ℚ) * (x i.castSucc)^m
    let q (m : ℕ) := (Nat.choose m b:ℚ) * (x (Fin.last n))^m
    have hq := hk₁ w q ha' (by simpa only [q,mul_assoc] using hb')
    convert hq using 1
    unfold jet eval2
    apply sum_congr rfl
    intro t _
    rw [mon,Fin.prod_univ_castSucc,mul_assoc]
    simp [sum_apply,w,q,first,last,exps]
  · cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last,D,Nat.cast_mul,mul_assoc] using hb
    | cast i => simpa using ha i

end Bounds.Roth
