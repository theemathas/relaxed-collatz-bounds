import Bounds.BasinJoin

/-!
# Stopping at comparable scales

The cumulative error of passing to smaller intervals is bounded by
a telescoping difference of reciprocal logarithms. This turns the
local oscillation estimate into a global uniform Cauchy criterion.
-/
noncomputable section
namespace Bounds.Basin
open Real Resample Finset Filter
open scoped Classical

variable {N M d : ℕ}

private theorem spend (hd : 10^19 ≤ d) (hm : 0 < log M)
    (hl : log M ≤ log N - (d:ℝ)/10) (hu : log N ≤ 200000000*(d:ℝ)) :
    1/(d:ℝ)^2 + 1/log N ≤ 1/log M := by
  have hi : (10:ℝ)^19 ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith only [hi]
  have hn : 0 < log N := by linarith only [hp,hm,hl]
  have he : log M ≤ log N := by linarith only [hl,hp]
  have h₁ := mul_le_mul (he.trans hu) hu hn.le (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hi (sq_nonneg (d:ℝ))
  field_simp
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hl (sq_nonneg (d:ℝ)),sq_nonneg (d:ℝ)]

private theorem descend :
    ∃ R : ℕ, ∀ M : ℕ, R ≤ M → 0 < log M →
    ∀ N : ℕ, M ≤ N → ∀ P, Stable P →
      ∃ X : ℕ, M ≤ X ∧ Near M X ∧
        freq P X + 1/log N ≤ freq P N + 1/log M := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 ready_large
  refine ⟨2^(100000000*(B+10^19)),?_⟩
  intro M hM hm N hMN P hp
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : Near M N
    · have hm' : 0 < M := lt_of_lt_of_le (by positivity) hM
      exact ⟨N,hMN,h,add_le_add_right (one_div_le_one_div_of_le hm
        (log_le_log (by positivity) (by exact_mod_cast hMN))) _⟩
    obtain ⟨d,hd,hN,hl,hu⟩ := horizon (by decide : 0<100000000)
      (by omega) (hM.trans hMN)
    push_cast at hl hu
    have hd' : 1 ≤ d := by omega
    have hn : 2^(1000*d) ≤ N :=
      (Nat.pow_le_pow_right (by decide : 0<2) (show 1000*d ≤ 100000000*d by omega)).trans hN
    obtain ⟨s,hs,he⟩ := minimum (hB d (by omega)) hd' hn hp
    let X := nextN N d s
    have hx : 0 < X := lt_trans (show 0<d from hd') (next_large hn hs)
    have hm' : 0 < M := lt_of_lt_of_le (by positivity) hM
    have hn' := hm'.trans_le hMN
    have hx' : log N - 4*(d:ℝ) ≤ log X ∧ log X ≤ log N - d/10 := next_shrink hn hd' hs
    have hh : (1:ℝ) ≤ d := by exact_mod_cast hd'
    have h₁ : log M < log X := by
      unfold Near at h
      linarith only [h,hl,hx'.1,hh]
    have h₂ : log X < log N := by linarith only [hx'.2,hh]
    have hlt {X Y : ℕ} (x : 0<X) (y : 0<Y) (h : log X < log Y) : X < Y :=
      Nat.cast_lt (α:=ℝ) |>.mp ((log_lt_log_iff (by positivity) (by positivity)).mp h)
    obtain ⟨Y,hY,h₃,h₄⟩ := ih X (hlt hx hn' h₂) (hlt hm' hx h₁).le
    have h₅ := spend (show 10^19 ≤ d by omega) (hm.trans h₁) hx'.2 (by linarith only [hu])
    change freq P X ≤ _ at he
    exact ⟨Y,hY,h₃,by linarith only [he,h₄,h₅]⟩

theorem globalize : ∃ B : ℕ, 1 ≤ B ∧ ∀ R : ℕ, B ≤ R → ∀ H : ℝ, 0 < H →
    2000/H ≤ log R → Neighbor R H → Flat R ((1-1/2000)*H) := by
  obtain ⟨B,hB⟩ := descend
  refine ⟨B+1,by omega,?_⟩
  intro R hR H h hu h₀
  have high (M N : ℕ) (hm : R ≤ M) (hn : M ≤ N) (P) (hp : Stable P) :
      freq P N ≤ freq P M + (1-1/2000)*H := by
    have hr : 0 < R := by omega
    have hb : B ≤ M := by omega
    have hc : 2000/H ≤ log M :=
      hu.trans (log_le_log (by positivity) (by exact_mod_cast hm))
    have hl : 0 < log M := lt_of_lt_of_le (by positivity) hc
    have ht : 1/log M ≤ H/2000 := by
      rw [div_le_div_iff₀ hl (by norm_num)]
      linarith only [(div_le_iff₀ h).mp hc]
    have hm' : 0 < M := hr.trans_le hm
    have hn' : 0 < N := hm'.trans_le hn
    have hl' := hl.trans_le (log_le_log (Nat.cast_pos.mpr hm') (Nat.cast_le (α:=ℝ) |>.mpr hn))
    obtain ⟨X,hX,hx,he⟩ := hB M hb hl N hn _ hp.compl
    linarith only [freq_compl P (hm'.trans_le hX),freq_compl P hn',he,
      h₀ M X hm hX hx P hp,ht,show 0 ≤ 1/log N by positivity]
  have hr : 0 < R := by omega
  intro M N hm hn P hp
  rcases le_total N M with h'|h'
  · exact high N M hn h' P hp
  linarith only [freq_compl P (hr.trans_le hm),freq_compl P (hr.trans_le hn),
    high M N hm h' _ hp.compl]

private theorem contract {T : ℕ} {H : ℝ} (hf : Flat T H) (h : 0 < H) :
    ∃ R : ℕ, Flat R ((1-1/2000)*H) := by
  obtain ⟨A,_,h₀⟩ := join_at hf h
  obtain ⟨B,_,hB⟩ := globalize
  obtain ⟨C,hC⟩ := eventually_atTop.1
    ((tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (2000/H)))
  refine ⟨A+B+C,hB _ (by omega) _ h (hC _ (by omega)) ?_⟩
  exact fun M N hm => h₀ M N (by omega)

theorem odd_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℕ, ∀ M N : ℕ, T ≤ M → T ≤ N → ∀ P, Stable P →
      |freq P M - freq P N| ≤ ε := by
  let r : ℝ := 1-1/2000
  have hh (k : ℕ) : ∃ T : ℕ, Flat T (r^k) := by
    induction k with
    | zero =>
      refine ⟨0,?_⟩
      intro M N _ _ P _
      rw [pow_zero]
      exact (freq_le P M).trans (le_add_of_nonneg_left (freq_nn ..))
    | succ k ih =>
      obtain ⟨T,hT⟩ := ih
      rw [pow_succ']
      exact contract hT (pow_pos (by unfold r;norm_num) k)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one he (show r<1 by unfold r;norm_num)
  obtain ⟨T,hT⟩ := hh k
  exact ⟨T,fun M N hm hn P hp => abs_le.mpr
    ⟨by linarith only [hk,hT N M hn hm P hp],by linarith only [hk,hT M N hm hn P hp]⟩⟩

theorem odd_tendsto {P : ℕ → Prop} (hp : Stable P) :
    ∃ c : ℝ, Tendsto (freq P) atTop (nhds c) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨T,hT⟩ := odd_uniform (half_pos he)
  refine ⟨T,?_⟩
  intro M hm N hn
  rw [Real.dist_eq]
  exact (hT M N hm hn P hp).trans_lt (half_lt_self he)

#print axioms odd_uniform
#print axioms odd_tendsto

end Bounds.Basin
