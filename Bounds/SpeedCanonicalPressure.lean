import Bounds.SpeedCanonicalCheck

/-! Bound the total weight of the surviving words at each length. -/

noncomputable section
namespace Bounds.SpeedCanonical
open Density Finset
open scoped Classical

def weight (d u : ℝ) (n w : ℕ) : ℝ :=
  d^(code n w).b * u^(code n w).a

def massAt (d u : ℝ) (n w : ℕ) : ℝ :=
  if Good n w then weight d u n w else 0

def charge (r : Table) (d u : ℝ) (n w : ℕ) : ℝ :=
  massAt d u n w * (atRow r (index r n w)).h

def Pressure (d u : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, (∑ w ∈ range (2^n), massAt d u n w) ≤ K

variable {r : Table} {p : Pair} {n w : ℕ} {d u : ℝ}

theorem weight_nonneg (hd : 0 ≤ d) (hu : 0 ≤ u) (n w : ℕ) : 0 ≤ weight d u n w := by
  unfold weight
  positivity

theorem massAt_nonneg (hd : 0 ≤ d) (hu : 0 ≤ u) (n w : ℕ) : 0 ≤ massAt d u n w := by
  unfold massAt
  split
  · exact weight_nonneg hd hu _ _
  exact le_rfl

theorem massAt_le (hd : 0 ≤ d) (hu : 0 ≤ u) (n w : ℕ) : massAt d u n w ≤ weight d u n w := by
  unfold massAt
  split
  · exact le_rfl
  exact weight_nonneg hd hu _ _

def Pair.down (p : Pair) : ℝ := p.d/(p.s:ℝ)
def Pair.up (p : Pair) : ℝ := p.u/(p.s:ℝ)

theorem mass_charge (h : check r p = true) (hd : 0 ≤ d) (hu : 0 ≤ u) (n w : ℕ) :
    massAt d u n w ≤ charge r d u n w := by
  by_cases g : Good n w
  · have ht : 1 ≤ (atRow r (index r n w)).h := positive h g (track h g)
    exact le_mul_of_one_le_right (massAt_nonneg hd hu n w) (by exact_mod_cast ht)
  simp [charge,massAt,g]

theorem row_charge (h : check r p = true) (hp : 0 < p.s) (g : Good n w) :
    let q := atRow r (index r n w)
    p.down*(atRow r q.d).h + p.up*(atRow r q.u).h ≤ q.h := by
  let q := atRow r (index r n w)
  have he : (p.d:ℝ)*(atRow r q.d).h + p.u*(atRow r q.u).h ≤ (p.s:ℝ)*q.h := by
    exact_mod_cast (edges h g (track h g)).2
  dsimp only [Pair.down,Pair.up]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_le_iff₀ (by positivity),mul_comm _ (p.s:ℝ)]
  exact he

theorem recurrence (h : check r p = true) (hp : 0 < p.s) (n w : ℕ) :
    charge r p.down p.up (n+1) (2*w) + charge r p.down p.up (n+1) (2*w+1) ≤
      charge r p.down p.up n w := by
  by_cases g : Good n w
  swap
  · have h₀ : ¬ Good (n+1) (2*w) := fun t => g ((show Good (n+1) (2*w+0) from t).init (by decide))
    have h₁ : ¬ Good (n+1) (2*w+1) := fun t => g (t.init (by decide))
    simp [charge,massAt,g,h₀,h₁]
  have hd : 0 ≤ p.down := by unfold Pair.down; positivity
  have hu : 0 ≤ p.up := by unfold Pair.up; positivity
  unfold charge
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_right (massAt_le hd hu _ _) (by positivity))
    (mul_le_mul_of_nonneg_right (massAt_le hd hu _ _) (by positivity))) ?_
  have he := mul_le_mul_of_nonneg_left (row_charge h hp g) (weight_nonneg hd hu n w)
  have hz : index r (n+1) (2*w) = (atRow r (index r n w)).d :=
    index_snoc r n w (show 0 < 2 by decide)
  have ho : index r (n+1) (2*w+1) = (atRow r (index r n w)).u :=
    index_snoc r n w (show 1 < 2 by decide)
  have cz : code (n+1) (2*w) = (code n w).step 0 := extend n w (show 0 < 2 by decide)
  rw [hz,ho,massAt,if_pos g]
  simp only [weight,cz,extend n w (show 1 < 2 by decide),Key.step,if_true,
    show ¬ (0:ℕ) = 1 by decide,if_false,pow_succ] at he ⊢
  linarith only [he]

theorem pressure_of_check (h : check r p = true) (hp : 0 < p.s) :
    Pressure p.down p.up := by
  have hd : 0 ≤ p.down := by unfold Pair.down; positivity
  have hu : 0 ≤ p.up := by unfold Pair.up; positivity
  refine ⟨charge r p.down p.up 0 0,
    mul_nonneg (massAt_nonneg hd hu _ _) (by positivity),fun n => ?_⟩
  apply le_trans (sum_le_sum (fun i _ => mass_charge h hd hu n i))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',sum_even_odd,←sum_add_distrib]
    exact (sum_le_sum (fun i _ => recurrence h hp n i)).trans ih

end Bounds.SpeedCanonical
