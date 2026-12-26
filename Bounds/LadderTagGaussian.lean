import Bounds.LadderTagAll
import Bounds.LadderTrackCompare

/-!
# The Gaussian fluctuation is asymptotically independent of every
ordinary coalescence class event

Uniformity allows the invariant event to change with N. Inputs are
sampled uniformly from 1 through N.
-/

noncomputable section
namespace Bounds.Tag
open Real Finset Variable Filter Plan Normal ProbabilityTheory
open scoped Classical Topology

def Phi (t : ℝ) := (gaussianReal 0 variance).real (Set.Iic t)

def Event (N : ℕ) (t r : ℝ) (s : ℕ) :=
  (s:ℝ) ≤ rate*log N + t*√(log N) + r

def Share (N : ℕ) (H : ℕ → Prop) := mass N (base H)/(N:ℝ)

def Joint (N : ℕ) (P : ℕ → Prop) (t : ℝ) :=
  mass N (mark P (Event N t 0))/(N:ℝ)

theorem limit_shift (t r : ℝ) :
    Tendsto (fun N : ℕ => Share N (Event N t r)) atTop (𝓝 (Phi t)) := by
  let A := fun N i => Track.baseScore N i-r/√(log N)
  have h : ArrayCLT A := by
    apply Track.base_law.near
    simp only [A,sub_sub_cancel,sum_const,card_range,nsmul_eq_mul]
    have hh : Tendsto (fun n : ℕ => |r/√(log n)|) atTop (𝓝 0) := by
      simpa only [abs_zero] using
        (show Tendsto (fun n : ℕ => r/√(log n)) atTop (𝓝 0) from
          tendsto_const_nhds.div_atTop root_log).abs
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with N hn
    field_simp
  apply (h.cdf t).congr'
  filter_upwards [root_log.eventually (eventually_gt_atTop 0)] with N hn
  have he (i : ℕ) : A N i ≤ t ↔ Event N t r (score 1 (i+1)) := by
    change (_-rate*log N)/√(log N)-r/√(log N) ≤ t ↔ _
    rw [←sub_div,div_le_iff₀ hn,Event]
    constructor <;> intro h' <;> linarith only [h']
  simp only [Share,mass,base,he]

theorem sum_one {P : ℕ → Prop} (hp : Basin.Stable P) :
    Basin.density P + Basin.density (fun x => ¬P x) = 1 := by
  have h := (Basin.odd_limit hp).add (Basin.odd_limit hp.compl)
  apply tendsto_nhds_unique h
  exact tendsto_const_nhds.congr'
    ((eventually_gt_atTop 0).mono fun _ hn => (Basin.freq_compl _ hn).symm)

theorem sum_share (P : ℕ → Prop) (N : ℕ) (t : ℝ) :
    Joint N P t+Joint N (fun x => ¬P x) t = Share N (Event N t 0) := by
  rw [Joint,Joint,Share,←add_div]
  unfold mass
  rw [Density.mass_eq,Density.mass_eq,Density.mass_eq,←sum_add_distrib]
  exact congrArg (·/(N:ℝ)) (sum_congr rfl fun i _ => by
    by_cases hp : P (i+1) <;> simp [mark,base,hp])

theorem enlarged (N W : ℕ) (t : ℝ) :
    mass N (base (Wide W (Event N t 0))) ≤ mass N (base (Event N t W)) := by
  apply Density.mass_mono le_rfl
  rintro i _ ⟨j,hj,h₁,_⟩
  unfold base Event at *
  have hh : (score 1 (i+1):ℝ) ≤ j+W := by exact_mod_cast h₁
  linarith only [hh,hj]

theorem upper (t : ℝ) {η : ℝ} (he : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ P, Basin.Stable P →
      Joint N P t ≤ Basin.density P*Phi t+2*η := by
  obtain ⟨W,hW⟩ := widen he
  filter_upwards [hW,(limit_shift t W).eventually
    (gt_mem_nhds (lt_add_of_pos_right (Phi t) he)),
    eventually_gt_atTop 0] with N hn h hN P hp
  have hp' := Basin.bounds hp
  have hv : Share N (Event N t W) ≤ Phi t+η := le_of_lt h
  have ha : Joint N P t ≤ Basin.density P*Share N (Event N t W)+η := by
    rw [Joint,Share,div_le_iff₀ (Nat.cast_pos.mpr hN),add_mul,
      mul_assoc, div_mul_cancel₀ _ (Nat.cast_pos (α:=ℝ) |>.mpr hN).ne',mul_comm η]
    exact (hn P hp _).trans (add_le_add
      (mul_le_mul_of_nonneg_left (enlarged ..) hp'.1) le_rfl)
  linarith only [ha,mul_le_mul_of_nonneg_left hv hp'.1,mul_le_mul_of_nonneg_right hp'.2 he.le]

theorem independent (t : ℝ) {η : ℝ} (he : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ P, Basin.Stable P →
      |Joint N P t-Basin.density P*Phi t| ≤ η := by
  have hh : 0<η/3 := by positivity
  filter_upwards [upper t hh,(limit_shift t 0).eventually
    (lt_mem_nhds (sub_lt_self (Phi t) hh))] with N hN h P hp
  have hv : Phi t-η/3 ≤ Share N (Event N t 0) := le_of_lt h
  have hs := congrArg (· * Phi t) (sum_one hp)
  apply abs_le.mpr
  constructor
  · linarith only [sum_share P N t,hv,hN _ hp.compl,hs]
  linarith only [hN P hp,he]

theorem constant {P : ℕ → Prop} (hp : Basin.Stable P) (t : ℝ) :
    Tendsto (fun N : ℕ => Joint N P t) atTop (𝓝 (Basin.density P*Phi t)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  filter_upwards [independent t (half_pos hd)] with N h
  rw [Real.dist_eq]
  exact (h P hp).trans_lt (half_lt_self hd)

#print axioms independent
#print axioms constant
end Bounds.Tag
