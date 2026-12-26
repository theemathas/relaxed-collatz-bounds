import Bounds.LadderVariableTilt

/-! A fixed fraction of the available bits can buy a square-root saving.
Use the same admissible moment tilt at every chosen block length. -/

noncomputable section
namespace Bounds.Variable
open Real Density Finset
open scoped Classical

def Miss {b : ℕ} (P : Budget.Policy b) (m e : ℕ) (x : ℕ) : Prop :=
  -(m:ℝ)*e/8 < halfScore.val P x

private theorem miss_mass {m e : ℕ} (hm : 0 < m) {d : ℝ} (hd : 0 < d)
    {P : Budget.Policy (340*m^2)}
    (hmom : halfScore.moment P (d/m) ≤ exp (-d/4)) (N : ℕ) :
    mass N (Miss (P.copies e) m e) ≤ ((N:ℝ)+2^(340*m^2*e))*exp (-d*e/8) := by
  let b := 340*m^2*e
  let Q : Budget.Policy b := P.copies e
  let t := d/(m:ℝ)
  have he : halfScore.moment Q t ≤ exp (-d*e/4) := by
    change halfScore.moment (P.copies e) t ≤ _
    rw [Budget.Score.copies,show -d*e/4 = e*(-d/4) by ring,exp_nat_mul]
    exact pow_le_pow_left₀ (by unfold Budget.Score.moment avg; positivity) hmom e
  have hg (g : ℕ) : mass (2^b) (fun i => Miss Q m e (g+i)) ≤
      (↑(2^b:ℕ):ℝ)*exp (-d*e/8) := by
    have hf (x : ℕ) : exp (t*halfScore.val Q (x%2^b)) = exp (t*halfScore.val Q x) :=
      by rw [Budget.Score.val_mod]
    have hs := sum_odd (fun x => exp (t*halfScore.val Q x)) hf g 1 (by decide)
    simp only [one_mul] at hs
    apply le_of_mul_le_mul_right _ (exp_pos (-d*e/8))
    apply (mass_tilt (fun i => exp (t*halfScore.val Q (g+i)))
      (fun _ => (exp_pos _).le) ?_).trans
    · rw [hs,mul_assoc,←exp_add,show -d*e/8+-d*e/8 = -d*e/4 by ring]
      unfold Budget.Score.moment avg at he
      push_cast
      exact (div_le_iff₀ (by positivity)).mp he |>.trans_eq (mul_comm _ _)
    intro i _ hi
    apply exp_le_exp.mpr
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_of_lt hi)
      (show 0 ≤ t by unfold t; positivity))
    unfold t
    exact le_of_eq (by field_simp)
  simpa using mass_complete (N:=N) (by positivity : 0 < 2^b) (exp_pos (-d*e/8)).le hg

private theorem copy_cap {b : ℕ} {P : Budget.Policy b} (hp : ∀ x, P.e x ≤ 1)
    (n x : ℕ) : (P.copies n).e x ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact Nat.add_le_add ih (hp _)

def Front (m e x : ℕ) : Prop :=
  ∃ a y f, Trace x a (340*m^2*e) y f ∧ f ≤ e ∧
    (a:ℝ) ≤ ((340*m^2*e:ℕ):ℝ)/2 - m*(e:ℝ)/8

theorem front_mass : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ m e N : ℕ, 0 < m →
    mass N (fun x => ¬ Front m e x) ≤ ((N:ℝ)+2^(340*m^2*e))*exp (-d*e/8) := by
  obtain ⟨d,hd,hd',h⟩ := common_tilt
  refine ⟨d,hd,hd',?_⟩
  intro m e N hm
  obtain ⟨P,he,hp⟩ := h m hm
  apply le_trans _ (miss_mass hm hd hp N)
  apply mass_mono le_rfl
  intro x _ hx
  by_contra h
  have hv := le_of_not_gt h
  rw [half_val] at hv
  exact hx ⟨_,_,_,(P.copies e).path x,copy_cap he e x,by linarith only [hv]⟩

#print axioms front_mass

end Bounds.Variable
