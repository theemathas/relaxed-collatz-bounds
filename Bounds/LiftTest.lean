import Bounds.LiftMass
import Bounds.ClockTail

/-! Transfer the joint residue estimate to tests of actual orbit
endpoints, with the clock retained. All sums have explicit cutoffs. -/
noncomputable section
namespace Bounds.Resample
open Real Finset Tao Prefix
open scoped Classical

def span (N b : ℕ) := N / 2^b - 1

def test (N r : ℕ) (P : ℕ → ℕ → Prop) (b v : ℕ) : ℝ :=
  2^b / (N:ℝ) * ∑ j ∈ range (span N b), units (P b (site (3^r) j v))

def prob (d s : ℕ) : ℝ := (words s d).card / (2:ℝ)^s

def weight (N d s : ℕ) : ℝ := 2^s / (3^d * (N:ℝ))

def partMass (N d m s : ℕ) (P : ℕ → ℕ → Prop) (t : ℕ) :=
  weight N d s * stack (fun t => span N (s+t)) m d (fun t => P (s+t)) t

variable {N b d s t m r : ℕ} {C : ℝ} {P : ℕ → ℕ → Prop}

theorem prob_nn (d s : ℕ) : 0 ≤ prob d s := by unfold prob; positivity

theorem partMass_nn (N d m s : ℕ) (P : ℕ → ℕ → Prop) (t : ℕ) :
    0 ≤ partMass N d m s P t := by
  unfold partMass weight stack
  refine mul_nonneg (by positivity) ?_
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => units_nn _

theorem span_le (N b : ℕ) : 2^b * span N b ≤ N :=
  le_trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)) (Nat.mul_div_le ..)

theorem test_unit (hN : 0 < N) (P : ℕ → ℕ → Prop) (r b v : ℕ) :
    0 ≤ test N r P b v ∧ test N r P b v ≤ 1 := by
  unfold test
  constructor
  · exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => units_nn _)
  refine le_trans (b := 2^b/(N:ℝ)*(∑ _j ∈ range (span N b), (1:ℝ))) ?_ ?_
  · exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => by unfold units; split <;> norm_num)
      (by positivity)
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,div_mul_eq_mul_div]
  rw [div_le_one (by positivity)]
  exact_mod_cast span_le N b

theorem test_top (N b r : ℕ) (P : ℕ → ℕ → Prop) :
    (∑ w ∈ words b r, test N r P b (res r b w))/2^b =
    stack (span N) r 0 P b / N := by
  simp only [test,stack,pow_zero,sum_range_one,mul_zero,add_zero,place,zero_add,←mul_sum]
  field_simp

theorem test_other (N b d m s : ℕ) (hs : s ≤ b) (P : ℕ → ℕ → Prop) :
    (∑ w ∈ words (b-s) m, (∑ j ∈ range (3^d),
      test N (d+m) P b (res m (b-s) w + 3^m*j))/3^d)/2^(b-s) =
    partMass N d m s P (b-s) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hs
  simp only [partMass,test,weight,stack,place,Nat.add_sub_cancel_left,div_eq_mul_inv,←mul_sum,←sum_mul]
  rw [pow_add]
  field_simp

def Mix (A : ℕ) (C : ℝ) : Prop :=
  ∀ (b d m : ℕ), 1 ≤ d → 9*d ≤ m →
    ∀ g : ℕ → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 1) →
    (∑ s ∈ range (b+1), ((words s d).card:ℝ) / 2^s *
        ((∑ w ∈ words (b-s) m, (∑ j ∈ range (3^d),
          g (res m (b-s) w + 3^m*j))/3^d)/2^(b-s))) ≤
        (∑ w ∈ words b (d+m), g (res (d+m) b w))/2^b + C/(m:ℝ)^A


variable {A : ℕ}

theorem per_clock (hm : Mix A C) (hN : 0 < N) (hd : 1 ≤ d) (hl : 9*d ≤ m)
    (b : ℕ) (P : ℕ → ℕ → Prop) :
    (∑ s ∈ range (b+1), prob d s * partMass N d m s P (b-s)) ≤
    stack (span N) (d+m) 0 P b / N + C/(m:ℝ)^A := by
  have h := hm b d m hd hl (test N (d+m) P b) (test_unit hN P _ _)
  rw [test_top] at h
  apply le_trans _ h
  apply le_of_eq
  exact sum_congr rfl fun s hs => congrArg (prob d s * ·)
    (test_other N b d m s (Nat.le_of_lt_succ (mem_range.mp hs)) P).symm

end Bounds.Resample
