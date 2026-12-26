import Bounds.LadderTagLaw
import Bounds.LadderPolicyBound

/-!
# Comparing score laws inside ordinary components

For arbitrary sets of scores, widening by one fixed distance covers
the influence of the invariant label at all sufficiently large input
scales. The distance depends only on the desired probability error.
-/

noncomputable section
namespace Bounds.Tag
open Real Density Finset Clock Resample Variable Filter Plan
open scoped Classical

variable {P H : ℕ → Prop} {N W L T d : ℕ} {η : ℝ}

def Wide (W : ℕ) (H : ℕ → Prop) (s : ℕ) := ∃ j, H j ∧ s ≤ j+W ∧ j ≤ s+W

def mark (P H : ℕ → Prop) (x s : ℕ) := P x ∧ H s

def base (H : ℕ → Prop) (_x s : ℕ) := H s

theorem mark_ok (hp : Basin.Stable P) (H : ℕ → Prop) : Stable (mark P H) :=
  fun _ x => and_congr_left' (hp x)

theorem base_ok (H : ℕ → Prop) : Stable (base H) :=
  fun _ _ => Iff.rfl

theorem initial (hp : Basin.Stable P) (hN : 0<N)
    (hf : Basin.freq P N ≤ Basin.density P+η) (hz : 0≤η)
    (hw : ∀ x<N, score 1 (2*x+1) ≤ W) :
    freq N 1 0 (mark P H) ≤ Basin.density P*freq N 1 0 (base (Wide W H))+η := by
  by_cases h : ∃ x<N, H (score 1 (2*x+1))
  · obtain ⟨j,hj,h⟩ := h
    have he : freq N 1 0 (base (Wide W H)) = 1 := by
      have hh : (N:ℝ) ≤ mass N (fun x => base (Wide W H) (2*x+1)
          (0+score 1 (2*x+1))) := by
        apply le_trans (b:=mass N (fun _ => True))
        · simp [mass]
        apply mass_mono le_rfl
        intro x hx _
        exact ⟨_,h,by have := hw x hx;omega,by have := hw j hj;omega⟩
      exact (div_eq_iff (Nat.cast_pos (α:=ℝ) |>.mpr hN).ne').mpr
        (by rw [one_mul];exact le_antisymm (mass_le ..) hh)
    rw [he,mul_one]
    apply le_trans _ hf
    exact div_le_div_of_nonneg_right
      (mass_mono le_rfl fun _ _ h => h.1) (Nat.cast_nonneg _)
  rw [freq,mass_zero (by
    intro x hx hh
    exact h ⟨x,hx,by simpa using hh.2⟩),zero_div]
  exact add_nonneg (mul_nonneg (Basin.bounds hp).1
    (div_nonneg (mass_nonneg ..) (Nat.cast_nonneg _))) hz

def Compare (P : ℕ → Prop) (W N : ℕ) (η : ℝ) :=
  ∀ H : ℕ → Prop,
    freq N 1 0 (mark P H) ≤ Basin.density P*freq N 1 0 (base (Wide W H))+η

theorem shifted (hp : Basin.Stable P) (h : Compare P W N η) (H : ℕ → Prop)
    (l : ℕ) : freq N 1 l (mark P H) ≤
      Basin.density P*freq N 1 l (base (Wide W H))+η := by
  have hh := h (fun s => H (l+s))
  simp only [freq,mark,Nat.zero_add,base] at hh ⊢
  apply hh.trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (Basin.bounds hp).1
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mass_mono le_rfl
  rintro i _ ⟨j,hj,h₁,h₂⟩
  exact ⟨_,hj,by omega,by omega⟩

theorem one_step (hp : Basin.Stable P) (sz : Size N d) (hs : Setup 1 d)
    (he : 0≤η) (h : ∀ s ∈ times d, Compare P W (nextN N d s) η) :
    Compare P W N (η+2/(d:ℝ)^7) := by
  intro H
  have hh : blend N 1 d (mark P H) ≤
      Basin.density P*blend N 1 d (base (Wide W H))+η := by
    apply le_trans (b:=∑ s ∈ times d, prob d s *
      (Basin.density P*freq (nextN N d s) 1 (s+d) (base (Wide W H))+η))
    · exact sum_le_sum fun s h₀ => mul_le_mul_of_nonneg_left
        (shifted hp (h s h₀) H (s+d)) (prob_nn ..)
    simp only [blend,mul_add,sum_add_distrib,←sum_mul]
    rw [mul_sum]
    apply add_le_add _ (mul_le_of_le_one_left he (total_le d))
    exact sum_le_sum fun s _ => le_of_eq (by ring)
  have ha := (abs_le.mp (hs.2.2 N sz _ (mark_ok hp H))).2
  have hb := (abs_le.mp (hs.2.2 N sz _ (base_ok (Wide W H)))).1
  rw [show (2:ℝ)/d^7 = 2*(1/d^7) by ring]
  linarith only [ha,hh,mul_le_mul_of_nonneg_left hb (Basin.bounds hp).1,
    mul_le_mul_of_nonneg_right (Basin.bounds hp).2 (by positivity : 0≤(1:ℝ)/d^7)]

theorem step_bound (hp : Basin.Stable P) (sz : Size N d) (hs : Setup 1 d)
    (hd : 10^12 ≤ (d:ℝ)) (he : 1/(d:ℝ) ≤ η)
    (h : ∀ s ∈ times d, Compare P W (nextN N d s) (η-1/(1+log (nextN N d s)))) :
    Compare P W N (η-1/(1+log N)) := by
  let A := η-1/(1+log N)-2/(d:ℝ)^7
  have hg (s : ℕ) (hh : s ∈ times d) :
      0≤A ∧ η-1/(1+log (nextN N d s)) ≤ A := by
    have hm := Clock.step sz (le_refl ε) hh rfl
    have hd' : 1 ≤ (d:ℝ) := by linarith only [hd]
    have hl : 2/(d:ℝ)^7 ≤ 10^6/(d:ℝ)^3 :=
      div_le_div₀ (by norm_num) (by norm_num)
        (pow_pos (zero_lt_one.trans_le hd') _) (pow_le_pow_right₀ hd' (by decide))
    have hh' : 1/(1+log (nextN N d s)) ≤ η :=
      le_trans (one_div_le_one_div_of_le (zero_lt_one.trans_le hd')
        (by linarith only [hm.lo,hm.low,hd])) he
    unfold A
    constructor <;> linarith only [hh',hl,gap hm hd]
  have hh : 2*d ∈ times d := by
    refine mem_filter.mpr ⟨mem_range.mpr (by have := sz.hd;omega),?_⟩
    push_cast
    rw [sub_self,abs_zero]
    exact mul_nonneg Plan.ep.le (Nat.cast_nonneg _)
  have h' := one_step (W:=W) hp sz hs (hg _ hh).1 (fun s ht H =>
    (h s ht H).trans (add_le_add le_rfl (hg s ht).2))
  unfold A at h'
  rwa [sub_add_cancel] at h'

theorem odd_wide (he : 0<η) : ∃ W : ℕ,
    ∀ᶠ N : ℕ in atTop, ∀ P : ℕ → Prop, Basin.Stable P → Compare P W N η := by
  obtain ⟨T₁,hT₁⟩ := Basin.odd_uniform (half_pos he)
  have ht : Tendsto (fun n : ℕ => 1/(1+log n)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop.2 (fun r => by
      filter_upwards [(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop
        (R:=ℝ))).eventually (eventually_ge_atTop r)] with n hn
      exact le_trans hn (le_add_of_nonneg_left zero_le_one)))
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop T₁).and
      (ht.eventually (gt_mem_nhds (half_pos he)))))
  have hu : Tendsto (fun d : ℕ => 1/(d:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨D,hD⟩ := eventually_atTop.1 (high_scale.eventually
    ((setup (R:=1) le_rfl).and ((eventually_ge_atTop T).and
      ((eventually_ge_atTop (10^12)).and (hu.eventually (gt_mem_nhds he))))))
  let W := (Nat.log 2 (2*D+1))^2
  refine ⟨W,?_⟩
  filter_upwards [eventually_ge_atTop T] with N hN P hp
  suffices hh : Compare P W N (η-1/(1+log N)) by
    have hl := log_nat_nonneg N
    exact fun H => (hh H).trans (add_le_add le_rfl (sub_le_self _ (by positivity)))
  induction N using Nat.strong_induction_on with
  | h N ih =>
    obtain ⟨hn,hn',hc⟩ := hT N hN
    change 1/(1+log N) < η/2 at hc
    rcases lt_or_ge N D with hd|hd
    · have hw (x : ℕ) (hx : x<N) : score 1 (2*x+1) ≤ W := by
        apply (now ..).trans
        rw [one_mul]
        exact Nat.pow_le_pow_left (Nat.log_mono_right (by omega : 2*x+1≤2*D+1)) _
      have hflat : Basin.Flat T₁ (η/2) :=
        fun m n hm hn P hp => by linarith only [(abs_le.mp (hT₁ m n hm hn P hp)).2]
      have hf := (abs_le.mp (hflat.limit hp hn')).2
      exact fun H => initial hp hn (by linarith only [hc,hf])
        (by linarith only [hc,he]) hw
    obtain ⟨hs,hd₁,hd₂,hd₃⟩ := hD N hd
    have sz := sized hn hs.1
    apply step_bound hp sz hs (by exact_mod_cast hd₂) (le_of_lt hd₃)
    intro s ht
    have hm := Clock.step sz (le_refl ε) ht rfl
    apply ih _ hm.lt
    apply hd₁.trans
    exact_mod_cast (show (Resample.scale N:ℝ) ≤ nextN N (Resample.scale N) s by
      linarith only [hm.lo,hm.low,log_le_sub_one_of_pos (Nat.cast_pos.mpr hm.hm),
        Nat.cast_nonneg (α:=ℝ) (Resample.scale N)])

#print axioms odd_wide
end Bounds.Tag
