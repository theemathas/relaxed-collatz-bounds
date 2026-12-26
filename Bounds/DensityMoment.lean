import Bounds.DensityCount

/-! Lower tails of the minimum up count with an exception penalty.
At each halving the first up is forced on odd inputs. On even inputs
the first optional pair of ups spends one exception, and parity returns
to even. Summing over the two possibilities is the geometric-series
factor in the exponential moment. -/

noncomputable section
namespace Bounds.Density
open RelaxedCollatz Real Finset

/-- A path through b halvings with simultaneous bounds on ups and
exceptional ups. The budgets may be negative in the induction. -/
def Fits (b : ℕ) (A E : ℝ) (x : ℕ) : Prop :=
  ∃ a y e, Trace x a b y e ∧ (a:ℝ) ≤ A ∧ (e:ℝ) ≤ E

theorem Fits.budgets {x b : ℕ} {A E : ℝ} (h : Fits b A E x) :
    0 ≤ A ∧ 0 ≤ E := by
  obtain ⟨a,y,e,_,ha,he⟩ := h
  exact ⟨(Nat.cast_nonneg a).trans ha,(Nat.cast_nonneg e).trans he⟩

theorem Fits.odd {x b : ℕ} {A E : ℝ} (h : Fits (b+1) A E x)
    (ho : x%2 ≠ 0) : Fits (b+1) (A-1) E (3*x+1) := by
  obtain ⟨a,y,e,p,ha,he⟩ := h
  cases p with
  | up q =>
    simp only [ho,if_false,Nat.add_zero] at he
    rw [Nat.cast_add,Nat.cast_one] at ha
    exact ⟨_,_,_,q,by linarith,he⟩
  | down => omega

theorem Fits.even {x b : ℕ} {A E : ℝ} (h : Fits (b+1) A E x)
    (hv : x%2 = 0) : Fits b A E (x/2) ∨ Fits (b+1) (A-2) (E-1) (9*x+4) := by
  obtain ⟨a,y,e,p,ha,he⟩ := h
  cases p with
  | down q =>
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact Or.inl ⟨_,_,_,q,ha,he⟩
  | up q =>
    simp only [hv,if_true,Nat.cast_add,Nat.cast_one] at he ha
    have fo : Fits (b+1) (A-1) (E-1) (3*x+1) := ⟨_,_,_,q,by linarith,by linarith⟩
    right
    rw [show A-2 = A-1-1 by ring,show 9*x+4=3*(3*x+1)+1 by ring]
    exact fo.odd (by omega)

def partition (t v : ℝ) : ℝ := (1+exp (-t)) / (1-exp (-(2*t+v)))

theorem partition_pos {t v : ℝ} (ht : 0 < t) (hv : 0 ≤ v) :
    0 < partition t v :=
  div_pos (by positivity) (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))

def MomentBound (t v : ℝ) (b : ℕ) : Prop :=
  ∀ (A E : ℝ) (g m : ℕ), m%2 ≠ 0 →
    mass (2^b) (fun i => Fits b A E (g+m*i)) ≤ exp (t*A+v*E)*(partition t v)^b

private theorem geom_identity (t v A E W : ℝ) (ht : 0 < t) (hv : 0 ≤ v) :
    exp (t*A+v*E)*W +
      exp (t*(A-2)+v*(E-1))*W/(1-exp (-(2*t+v))) =
    exp (t*A+v*E)*W/(1-exp (-(2*t+v))) := by
  have hd : 0 < 1-exp (-(2*t+v)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  rw [show t*(A-2)+v*(E-1)=t*A+v*E+ -(2*t+v) by ring,exp_add (t*A+v*E) (-(2*t+v))]
  apply mul_right_cancel₀ hd.ne'
  rw [add_mul,div_mul_cancel₀ _ hd.ne',div_mul_cancel₀ _ hd.ne']
  ring

theorem moment_even {t v : ℝ} {b : ℕ}
    (ht : 0 < t) (hv : 0 ≤ v) (hb : MomentBound t v b)
    (A E : ℝ) (g m : ℕ) (hm : m%2 ≠ 0) (hg : g%2 = 0) :
    mass (2^b) (fun i => Fits (b+1) A E (g+m*(2*i))) ≤
      exp (t*A+v*E)*(partition t v)^b/(1-exp (-(2*t+v))) := by
  have hd : 0 < 1-exp (-(2*t+v)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hw := partition_pos ht hv
  obtain ⟨k,hk⟩ := exists_nat_gt E
  induction k generalizing A E g m with
  | zero =>
    rw [mass_zero]
    · positivity
    intro _ _ h
    exact hk.not_ge (by simpa using h.budgets.2)
  | succ k ih =>
    let Q := fun i => Fits b A E (g/2+m*i)
    let R := fun i => Fits (b+1) (A-2) (E-1) ((9*g+4)+(9*m)*(2*i))
    have hQ := hb A E (g/2) m hm
    have hR := ih (A-2) (E-1) (9*g+4) (9*m) (by omega) (by omega)
      (by push_cast at hk; linarith)
    apply (mass_mono (Q := fun i => Q i ∨ R i) le_rfl ?_).trans
    · exact (mass_or _ _ _).trans ((add_le_add hQ hR).trans
        (geom_identity t v A E _ ht hv).le)
    intro i _ h
    have he : g+m*(2*i)=g+2*(m*i) := by ring
    rcases h.even (by rw [he]; omega) with q|r
    · left
      rw [he,show (g+2*(m*i))/2=g/2+m*i by omega] at q
      exact q
    right
    rw [show 9*(g+m*(2*i))+4=(9*g+4)+(9*m)*(2*i) by ring] at r
    exact r

theorem moment_odd {t v : ℝ} {b : ℕ}
    (ht : 0 < t) (hv : 0 ≤ v) (hb : MomentBound t v b)
    (A E : ℝ) (g m : ℕ) (hm : m%2 ≠ 0) (hg : g%2 ≠ 0) :
    mass (2^b) (fun i => Fits (b+1) A E (g+m*(2*i))) ≤
      exp (t*(A-1)+v*E)*(partition t v)^b/(1-exp (-(2*t+v))) := by
  apply le_trans _ (moment_even ht hv hb (A-1) E (3*g+1) (3*m) (by omega) (by omega))
  apply mass_mono le_rfl
  intro i _ h
  have q := h.odd (by rw [show g+m*(2*i)=g+2*(m*i) by ring]; omega)
  rw [show 3*(g+m*(2*i))+1=(3*g+1)+(3*m)*(2*i) by ring] at q
  exact q

theorem mass_fits_split (b g m : ℕ) (A E : ℝ) :
    mass (2^(b+1)) (fun i => Fits (b+1) A E (g+m*i)) =
      mass (2^b) (fun i => Fits (b+1) A E (g+m*(2*i))) +
      mass (2^b) (fun i => Fits (b+1) A E (g+m+m*(2*i))) := by
  rw [pow_succ',mass_eq,sum_even_odd,mass_eq,mass_eq]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show g+m*(2*i+1)=g+m+m*(2*i) by ring]

theorem moment_bound {t v : ℝ} (ht : 0 < t) (hv : 0 ≤ v) (b : ℕ) : MomentBound t v b := by
  induction b with
  | zero =>
    intro A E g m _
    by_cases h : 0 ≤ A ∧ 0 ≤ E
    · apply (mass_le _ _).trans
      simpa using one_le_exp (add_nonneg (mul_nonneg ht.le h.1) (mul_nonneg hv h.2))
    rw [mass_zero (fun _ _ q => h q.budgets),pow_zero]
    positivity
  | succ b ih =>
    intro A E g m hm
    have he : exp (t*A+v*E)*(partition t v)^b/(1-exp (-(2*t+v))) +
        exp (t*(A-1)+v*E)*(partition t v)^b/(1-exp (-(2*t+v))) =
        exp (t*A+v*E)*(partition t v)^(b+1) := by
      rw [show t*(A-1)+v*E=t*A+v*E+ -t by ring,exp_add (t*A+v*E) (-t),pow_succ]
      unfold partition
      ring
    rw [mass_fits_split,← he]
    by_cases h : g%2 = 0
    · exact add_le_add (moment_even ht hv ih _ _ _ _ hm h)
        (moment_odd ht hv ih _ _ _ _ hm (by omega))
    rw [add_comm]
    exact add_le_add (moment_even ht hv ih _ _ _ _ hm (by omega))
      (moment_odd ht hv ih _ _ _ _ hm h)

def logZ (t v : ℝ) : ℝ := log (partition t v / 2)

theorem mass_fits {t v : ℝ} (ht : 0 < t) (hv : 0 ≤ v)
    (b M : ℕ) (A E : ℝ) :
    mass M (Fits b A E) ≤ ((M:ℝ)+2^b)*exp (t*A+v*E+logZ t v*b) := by
  have hp := partition_pos ht hv
  have hs (g : ℕ) : mass (2^b) (fun i => Fits b A E (g+i)) ≤
      (↑(2^b:ℕ):ℝ)*exp (t*A+v*E+logZ t v*b) := by
    have h := moment_bound ht hv b A E g 1 (by norm_num)
    simp only [one_mul] at h
    rw [Nat.cast_pow,Nat.cast_ofNat,exp_add,mul_comm (logZ t v),exp_nat_mul,
      logZ,exp_log (by positivity),div_pow]
    apply h.trans
    exact le_of_eq (by field_simp)
  simpa using mass_complete (N := M) (by positivity : 0 < 2^b)
    (exp_pos (t*A+v*E+logZ t v*b)).le hs

end Bounds.Density
