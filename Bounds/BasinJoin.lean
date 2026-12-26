import Bounds.BasinGeometry
import Bounds.BasinClockLaw

/-!
# A uniform decrease of oscillation on neighboring logarithmic scales
-/
noncomputable section
namespace Bounds.Basin
open Real Resample Finset Filter
open scoped Classical

variable {N M d D i I u v T : ℕ} {H : ℝ}

def Flat (T : ℕ) (H : ℝ) : Prop :=
  ∀ M N : ℕ, T ≤ M → T ≤ N → ∀ P, Stable P → freq P M ≤ freq P N + H

def Near (M N : ℕ) := log N - log M ≤ log M / 1000000

private theorem clocks_match
    (hn : 2^(1000*D) ≤ N) (hm : 2^(1000*d) ≤ M)
    (hD : d ≤ D) (hD' : D ≤ 2*d)
    (hi : 0 < I) (hl : 100*I^2 ≤ d) (hu : d ≤ 400*I^2)
    (hj : u ≤ I) (hk : v ≤ I) (hi' : i < I)
    (hd : 1/(d:ℝ) ≤ H/10000)
    (hz : |(log N-log M)-((D:ℝ)-d)*drift-((u:ℝ)-v)*log 2| ≤ H/100) :
    0 < marked N D u i ∧ 0 < marked M d v i ∧
    |log (marked N D u i) - log (marked M d v i)| ≤ H/2 := by
  have hs := (central hi (hl.trans hD) (show D ≤ 800*I^2 by omega) (show u+i ≤ 2*I by omega)).1
  have ht := (central hi hl (show d ≤ 800*I^2 by omega) (show v+i ≤ 2*I by omega)).1
  have hp : 0 < d := by nlinarith
  have hp' := hp.trans_le hD
  refine ⟨hp'.trans (next_large hn hs),hp.trans (next_large hm ht),?_⟩
  have hd' : 1/(D:ℝ) ≤ H/10000 :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hD)).trans hd
  obtain ⟨hn₁,hn₂⟩ := next_log hn hp' hs
  obtain ⟨hm₁,hm₂⟩ := next_log hm hp ht
  push_cast at hn₁ hn₂ hm₁ hm₂
  unfold drift at hz
  unfold marked
  rw [abs_le] at hz ⊢
  constructor <;>
    linarith only [hn₁,hn₂,hm₁,hm₂,hz.1,hz.2,hd,hd',show 0 ≤ 1/(d:ℝ) by positivity]

private theorem join (hf : Flat T H) (hp : Stable P)
    (hn : 2^(1000*D) ≤ N) (hm : 2^(1000*d) ≤ M)
    (hD : d ≤ D) (hD' : D ≤ 2*d)
    (hi : 0 < I) (hl : 100*I^2 ≤ d) (hu : d ≤ 400*I^2)
    (hj : u ≤ I) (hk : v ≤ I)
    (hr : Ready d) (hr' : Ready D) (hT : T ≤ 2^d)
    (hd : 1/(d:ℝ) ≤ H/10000)
    (hz : |(log N-log M)-((D:ℝ)-d)*drift-((u:ℝ)-v)*log 2| ≤ H/100) :
    freq P N ≤ freq P M + (1-1/1000)*H := by
  obtain ⟨s,hs,hs'⟩ := lower_clock hr' hn hp.compl hi (hl.trans hD) (by omega) hj
  obtain ⟨t,ht,ht'⟩ := lower_clock hr hm hp hi hl (by omega) hk
  have hs₀ := next_large hn hs
  have ht₀ := next_large hm ht
  have hh := hT.trans (Nat.pow_le_pow_right (by decide) hD)
  have hf' := hf _ _ (hh.trans (next_pow hn hs)) (hT.trans (next_pow hm ht)) P hp
  have hcs := freq_compl P (Nat.zero_lt_of_lt hs₀)
  have hc := freq_compl P (lt_of_lt_of_le (by positivity) hn)
  have he : ∑ i ∈ range I, (1-H/2) ≤
      (∑ i ∈ range I, freq (fun x => ¬P x) (marked N D u i)) +
      (∑ i ∈ range I, freq P (marked M d v i)) := by
    rw [←sum_add_distrib]
    refine sum_le_sum fun i hi' => ?_
    obtain ⟨h₁,h₂,h₃⟩ := clocks_match hn hm hD hD' hi hl hu hj hk (mem_range.mp hi') hd hz
    have hu' := freq_log P h₂ h₁
    rw [abs_sub_comm] at hu'
    linarith only [freq_compl P h₁,h₃,hu']
  have hw := mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ)≤1/(300*(I:ℝ)))
  rw [sum_const,card_range,nsmul_eq_mul,
    show 1/(300*(I:ℝ))*(I*(1-H/2))=(1-H/2)/300 by field_simp,mul_add] at hw
  have hpd : 1 ≤ d := by nlinarith
  have hd' : 1/(d:ℝ)^2 ≤ H/10000 := (one_div_le_one_div_of_le (by positivity)
    (le_self_pow₀ (by exact_mod_cast hpd : (1:ℝ) ≤ d) (by decide : 2≠0))).trans hd
  have hD₀ : 1/(D:ℝ)^2 ≤ H/10000 := (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hD) _)).trans hd'
  linarith only [hf',hs',ht',hd',hD₀,hcs,hc,hw,show 0 ≤ 1/(d:ℝ)^2 by positivity]

def Neighbor (R : ℕ) (H : ℝ) : Prop :=
  ∀ M N : ℕ, R ≤ M → M ≤ N → Near M N →
    ∀ P, Stable P → freq P N ≤ freq P M + (1-1/1000)*H

theorem join_horizon {S K : ℕ} (hf : Flat T H) (hK : Matched K (H/100))
    (hs : 100 ≤ S) (hs' : T ≤ 2^S) (hr : ∀ d ≥ S, Ready d)
    (hk : 2*K ≤ S) (hk' : 400*K^2 ≤ S) (hε : 1/(S:ℝ) ≤ H/10000) :
    Neighbor (2^(4000*S)) H := by
  intro M N hR hMN hn P hp
  obtain ⟨d,hd,hm,_,hl⟩ := horizon (by decide : 0<4000) (by omega) hR
  have hm' : 0 < M := lt_of_lt_of_le (by positivity) hR
  have hz : 0 ≤ log N-log M := sub_nonneg.mpr
    (log_le_log (Nat.cast_pos.mpr hm') (by exact_mod_cast hMN))
  have hz' : log N-log M ≤ (d:ℝ)/10 := by
    unfold Near at hn
    push_cast at hl
    linarith only [hn,hl,Nat.cast_nonneg (α:=ℝ) d]
  obtain ⟨D,u,v,hD,hD',hu,hv,he⟩ := hK d (by omega) _ hz hz'
  obtain ⟨I,hi,hil,hiu⟩ := common_width d (by omega)
  have hki : K ≤ I := by nlinarith
  have hd' : 1/(d:ℝ) ≤ H/10000 := (one_div_le_one_div_of_le
    (by exact_mod_cast (show 0<S by omega)) (by exact_mod_cast hd)).trans hε
  exact join hf hp ((Nat.pow_le_pow_right (by decide : 0<2)
    (show 1000*D ≤ 4000*d by omega)).trans (hm.trans hMN))
    ((Nat.pow_le_pow_right (by decide : 0<2) (show 1000*d ≤ 4000*d by omega)).trans hm)
    hD hD' hi hil hiu (hu.trans hki) (hv.trans hki)
    (hr _ hd) (hr _ (hd.trans hD)) (hs'.trans
      (Nat.pow_le_pow_right (by decide) hd)) hd' he

theorem join_at (hf : Flat T H) (h : 0 < H) :
    ∃ R : ℕ, 1 ≤ R ∧ Neighbor R H := by
  obtain ⟨K,hK⟩ := match_phase (by positivity : 0<H/100)
  obtain ⟨B,hB⟩ := eventually_atTop.1 ready_large
  obtain ⟨A,hA⟩ := exists_nat_gt (10000/H)
  let S := 100+B+T+A+2*K+400*K^2
  have hd : 1/(S:ℝ) ≤ H/10000 := by
    have hp : 0 < S := by unfold S;omega
    have ha : (A:ℝ) ≤ S := by exact_mod_cast (show A≤S by unfold S;omega)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [(div_lt_iff₀ h).mp hA,mul_le_mul_of_nonneg_left ha h.le]
  have ht : T < 2^S := lt_of_le_of_lt (show T ≤ S by unfold S;omega) Nat.lt_two_pow_self
  exact ⟨_,one_le_pow₀ (by decide),join_horizon hf hK (by unfold S;omega) ht.le
    (fun d hd => hB d (by unfold S at hd;omega)) (by unfold S;omega) (by unfold S;omega) hd⟩

end Bounds.Basin
