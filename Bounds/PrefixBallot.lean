import Bounds.PrefixRare

/-! A single integer-valued statistic on a large lift recovers the
truth for every exception cap at the same time, outside a small set. -/
namespace Bounds.Prefix
open Real Density Trade Filter Finset

def ballot (d E M : ℕ) : Bool :=
  decide (2^M < 4*((range (2^M)).filter
    (fun y => decide (2^M ≤ 2*y) && vote d E M y)).card)

variable {x d E F M y : ℕ}

theorem search_mono (hx : 0 < x) (hef : E ≤ F) (T M : ℕ)
    (hv : search T x E M = true) : search T x F M = true := by
  obtain ⟨a,z,e,q,he,h⟩ := (search_spec hx).mp hv
  exact (search_spec hx).mpr ⟨a,z,e,q,he.trans hef,h⟩

theorem vote_mono (hd : 0 < d) (hef : E ≤ F)
    (hv : vote d E M y = true) : vote d F M y = true := by
  apply (vote_spec hd).mpr
  intro T ht p
  obtain ⟨a,z,e,q,he,h⟩ := (vote_spec hd).mp hv _ ht p
  exact ⟨a,z,e,q,he.trans hef,h⟩

theorem threshold (hd : 0 < d) :
    ∃ m : ℕ, ∀ E, Feasible d 1 E ↔ m ≤ E := by
  have h : ∃ m, Feasible d 1 m := by
    obtain ⟨a,b,p,_⟩ := steps_runs (tau_attained hd)
    obtain ⟨f,q⟩ := trace_of_runs p
    exact ⟨f,a,b,f,q,le_rfl⟩
  classical
  refine ⟨Nat.find h,fun E => ⟨Nat.find_min' h,?_⟩⟩
  intro he
  obtain ⟨a,b,f,q,hf⟩ := Nat.find_spec h
  exact ⟨a,b,f,q,hf.trans he⟩

def error (d M y : ℕ) : Prop :=
  ¬ ∀ E, vote d E M y = true ↔ Feasible d 1 E

theorem simultaneous (hd : 0 < d) : Small (error d) := by
  obtain ⟨m,hm⟩ := threshold hd
  have hu := right hd ((hm m).mpr le_rfl)
  by_cases hz : m = 0
  · apply hu.mono
    refine Eventually.of_forall fun M y h hv => h fun E => ?_
    have he : m ≤ E := by omega
    exact iff_of_true (vote_mono hd he hv) ((hm E).mpr he)
  have hl := wrong hd (show ¬Feasible d 1 (m-1) by rw [hm]; omega)
  apply (hu.or hl).mono
  refine Eventually.of_forall fun M y h => ?_
  by_contra hv
  have hv₁ : vote d m M y = true := of_not_not (fun k => hv (.inl k))
  have hv₂ : vote d (m-1) M y ≠ true := fun k => hv (.inr k)
  apply h
  intro E
  rw [hm]
  exact ⟨fun q => by
    by_contra! h'
    exact hv₂ (vote_mono hd (by omega : E ≤ m-1) q),fun k => vote_mono hd k hv₁⟩

theorem ballot_spec :
    ballot d E M = true ↔
    (2:ℝ)^M < 4*mass (2^M) (fun y => 2^M ≤ 2*y ∧ vote d E M y = true) := by
  classical
  simp only [ballot,decide_eq_true_eq,Bool.and_eq_true,mass]
  norm_cast
  apply iff_of_eq
  congr 3
  all_goals ext; simp

private lemma majority (hM : 0 < M)
    (h : 4*mass (2^M) (fun y => 2^M ≤ 2*y ∧ error d M y) < (2:ℝ)^M) :
    ∀ E, ballot d E M = true ↔ Feasible d 1 E := by
  intro E
  rw [ballot_spec]
  let err := fun y => 2^M ≤ 2*y ∧ error d M y
  let win := fun y => 2^M ≤ 2*y ∧ vote d E M y = true
  constructor
  · intro hv
    by_contra hf
    have hm : mass (2^M) win ≤ mass (2^M) err := mass_mono le_rfl
      (fun y _ h => ⟨h.1,fun k => hf ((k E).mp h.2)⟩)
    change 4*mass _ err < _ at h
    change _ < 4*mass _ win at hv
    linarith only [hv,h,hm]
  intro hf
  have h₂ : 2^M = 2*2^(M-1) := by
    rw [←pow_succ',Nat.sub_add_cancel hM]
  have h₃ : mass (2^M) (fun y => 2^M ≤ 2*y) ≤ mass (2^M) win + mass (2^M) err := by
    apply le_trans _ (mass_or ..)
    apply mass_mono le_rfl
    intro y _ hy
    by_cases he : error d M y
    · exact .inr ⟨hy,he⟩
    exact .inl ⟨hy,(of_not_not he E).mpr hf⟩
  have h₄ : (2:ℝ)^M ≤ mass (2^M) (fun y => 2^M ≤ 2*y) + 2^(M-1) := by
    have h₀ : mass (2^M) (fun _ => True) = (2:ℝ)^M := by simp [mass]
    rw [←h₀]
    have hs := mass_small (2^M) (2^(M-1))
    rw [Nat.cast_pow,Nat.cast_ofNat] at hs
    apply le_trans _ ((mass_or _ _ _).trans (add_le_add le_rfl hs))
    exact mass_mono le_rfl fun y _ _ => by omega
  have h₅ : (2:ℝ)^M = 2*2^(M-1) := by exact_mod_cast h₂
  change 4*mass _ err < _ at h
  change _ < 4*mass _ win
  linarith only [h,h₃,h₄,h₅]

theorem recover (hd : 0 < d) :
    ∀ᶠ M : ℕ in atTop, ∀ E, ballot d E M = true ↔ Feasible d 1 E := by
  obtain ⟨c,hc,h⟩ := simultaneous hd
  filter_upwards [h,eventually_gt_atTop 0,
    (root_grow.const_mul_atTop hc).eventually (eventually_gt_atTop (log 4))] with M hm hM ht
  apply majority hM
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm (by norm_num))
  rw [neg_mul,exp_neg,←div_eq_mul_inv,←mul_div_assoc,div_lt_iff₀ (exp_pos _),mul_comm 4]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  exact (log_lt_iff_lt_exp (by norm_num)).mp ht

end Bounds.Prefix
