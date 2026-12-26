import Bounds.ProgressMass
import Bounds.ExtraIter
import Bounds.ExtraTranslate

/-! Normalizing the arithmetic progression comparison. -/
noncomputable section
namespace Bounds.Progress
open Resample Tao Finset
open scoped Classical

def failure (C : ℝ) (N e a z : ℕ) :=
  Density.mass N (fun x => ¬ hit C (3^e*N) z (3^e*x+a)) / N

variable {e r N b : ℕ}

theorem complement (C : ℝ) (N e a z : ℕ) (hn : 0<N) :
    failure C N e a z + successes C N e a z / N = 1 := by
  rw [failure,successes,←add_div,div_eq_one_iff_eq (by positivity),Density.mass_eq,
    Density.mass_eq,←sum_add_distrib]
  trans ∑ _ ∈ range N, (1:ℝ)
  · exact sum_congr rfl fun x _ => by by_cases h : hit C (3^e*N) z (3^e*x+a) <;> simp [h]
  simp

theorem left (N b r e : ℕ) (P : ℕ → ℕ → Prop) :
    (∑ w ∈ words b r, (∑ j ∈ range (3^e),
      Resample.test N (e+r) P b (res r b w + 3^r*j))/3^e)/2^b =
    stack (span N) r e P b / (↑(3^e*N:ℕ):ℝ) := by
  simp only [Resample.test,stack,place,div_eq_mul_inv,←mul_sum,←sum_mul]
  push_cast
  field_simp

theorem right (N b r e a : ℕ) (P : ℕ → ℕ → Prop) :
    (∑ w ∈ words b r,
      Resample.test N (e+r) P b (shifted r e b (freq e a b) w))/2^b =
    chosen N r e a b P / N := by
  simp only [Resample.test,chosen,←mul_sum]
  field_simp

def Lift (A B : ℕ) (K : ℝ) : Prop :=
  ∀ b e r : ℕ, 1 ≤ e → B*e ≤ r →
    ∀ g : ℕ → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 1) → ∀ k : ℕ,
      (∑ w ∈ words b r, (∑ j ∈ range (3^e), g (res r b w + 3^r*j))/3^e)/2^b ≤
      (∑ w ∈ words b r, g ((res (e+r) b w + 3^r*k)%3^(e+r)))/2^b +
        K/(r:ℝ)^A

def sumAt (N r e : ℕ) (P : ℕ → ℕ → Prop) (S : Finset ℕ) :=
  (∑ b ∈ S, stack (span N) r e P b) / (↑(3^e*N:ℕ):ℝ)

theorem sum_upper {A B a : ℕ} {K : ℝ} (hl : Lift A B K)
    (he : 1 ≤ e) (hr : B*e ≤ r) (ht : 0<r) (hn : 0<N) (ha : a < 3^e)
    (C : ℝ) (z : ℕ) (S : Finset ℕ) :
    sumAt N r e (land (3^e*N) r z C) S ≤
      successes C N e a z / N + S.card * (K/(r:ℝ)^A) := by
  let P := land (3^e*N) r z C
  have p (b : ℕ) : stack (span N) r e P b / (↑(3^e*N:ℕ):ℝ) ≤
      chosen N r e a b P / N + K/(r:ℝ)^A := by
    rw [←left,←right]
    exact hl b e r he hr _ (test_unit hn P _ _) _
  have h := sum_le_sum (s:=S) (fun b _ => p b)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,div_eq_mul_inv,←sum_mul] at h
  apply h.trans
  apply add_le_add_left
  rw [←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (selected ht ha S N z C) (by positivity)

theorem sum_fail {S : Finset ℕ} (hr : 0<r)
    (he : ∀ b ∈ S, (b:ℝ)+r ≤ Real.log (3^e*N:ℕ) / 10) (C : ℝ) (z : ℕ) :
    sumAt N r e (fun b y => ¬land (3^e*N) r z C b y) S ≤ fail C z (3^e*N) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply count hr (fun _ _ _ h => fit e h)
  intro b hb x hbad hv
  obtain ⟨t,h₁,h₂,h₃⟩ := hv
  have ht : b+r ≤ t := by exact_mod_cast (he b hb).trans h₁
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [add_comm (b+r),Function.iterate_add_apply] at h₃
  exact hbad ⟨k,h₁,h₂,h₃⟩

end Bounds.Progress
