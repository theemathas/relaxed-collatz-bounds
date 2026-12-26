import Bounds.LadderTagPassage

/-!
# Actual ordinary stopping time inside any finite terminal basin

A finite target can, in particular, be a point on a cycle. The result
allows nonterminating orbits. Their complement enters the limiting
formula by its density.
-/

noncomputable section
namespace Bounds.Track
open Real Density Finset Variable Plan Filter Normal ProbabilityTheory
open scoped Classical Topology

def BasinOf (Q : ℕ → Prop) (x : ℕ) := ∃ j : ℕ, Q (Prefix.ordinary^[j] x)

def Finishes (Q : ℕ → Prop) (x : ℕ) (t : ℝ) :=
  ∃ j : ℕ, Q (Prefix.ordinary^[j] x) ∧ (j:ℝ) ≤ rate*log x + t*√(log x)

def Checked (Q : ℕ → Prop) (t : ℝ) (N x : ℕ) :=
  if BasinOf Q x then Finishes Q x t else Tag.Event N t 0 (score 1 x)

variable {Q : ℕ → Prop} {N x k B u : ℕ} {c t r : ℝ}

theorem finite (hB : ∀ y, Q y → y≤B) (u : ℕ) :
    ∃ K : ℕ, (∀ y, Q y → score 1 y ≤ K) ∧
      ∀ y ≤ 2^u, BasinOf Q y → ∃ k ≤ K, Q (Prefix.ordinary^[k] y) := by
  let h (y : ℕ) : ℕ := if h : BasinOf Q y then Nat.find h else 0
  let C := (Nat.log 2 B)^2
  refine ⟨C + ∑ y ∈ range (2^u+1), h y,?_,?_⟩
  · intro y hy
    apply le_trans _ (Nat.le_add_right ..)
    apply (now ..).trans
    rw [one_mul]
    exact Nat.pow_le_pow_left (Nat.log_mono_right (hB y hy)) _
  intro y hy hx
  refine ⟨h y,?_,?_⟩
  · exact le_trans (single_le_sum (f:=h) (fun i _ => Nat.zero_le _) (mem_range.mpr
      (Nat.lt_succ_of_le hy))) (Nat.le_add_left ..)
  rw [show h y = Nat.find hx from dif_pos hx]
  exact Nat.find_spec hx

theorem close_stop (hs : Basin.Stable (BasinOf Q))
    (hk : ∀ y, Q y → score 1 y ≤ k)
    (hc : ∀ y ≤ 2^u, BasinOf Q y → ∃ j ≤ k, Q (Prefix.ordinary^[j] y))
    (hn : 0<log N) (hr : 0<r) (hx : 0<x) (hx' : x≤N) (hh : N*r ≤ x)
    (h₁ : 1/r ≤ r*√(log N)) (h₂ : 1/r ≤ r^2*log N)
    (h₃ : k ≤ r*√(log N)) (h₄ : log ((2:ℝ)^u) ≤ c*log N)
    (hf : Follows u c r N x) (t : ℝ) :
    Matches (Checked Q t N x) (normalized (score 1) N x) t ((32+|t|)*r) := by
  have hp := Real.sqrt_pos.mpr hn
  have ha := log_le_log (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hx')
  have hb := gap hr hx (hx.trans_le hx') hh
  have h₅ : rate*(log N-log x) ≤ 30*(r*√(log N)) :=
    mul_le_mul rate_le (hb.trans h₁) (sub_nonneg.mpr ha) (by norm_num)
  have h₆ := mul_nonneg rate_pos.le (sub_nonneg.mpr ha)
  have ht : |t*(√(log N)-√(log x))| ≤ |t| * (r*√(log N)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (roots hr ha (hb.trans h₂) hn) (abs_nonneg _)
  rw [Matches,Checked,normalized,div_le_iff₀ hp,div_le_iff₀ hp]
  by_cases h : BasinOf Q x
  · rw [if_pos h]
    constructor
    · intro hlow
      obtain ⟨j,hj,hj'⟩ := hf _ le_rfl h₄
      have hq : Prefix.ordinary^[j] x ≤ 2^u := by exact_mod_cast hj.1
      obtain ⟨l,hl,hy⟩ := hc _ hq ((hs.iter _ _).mpr h)
      refine ⟨l+j,by rw [Function.iterate_add_apply];exact hy,?_⟩
      rw [Nat.cast_add]
      have hv := mul_nonneg rate_pos.le
        (log_nonneg (show (1:ℝ)≤2^u from one_le_pow₀ (by norm_num)))
      linarith only [hlow,h₅,(abs_le.mp ht).2,(abs_le.mp hj').1,hv,h₃,
        Nat.cast_le (α:=ℝ) |>.mpr hl]
    rintro ⟨j,hj,hj'⟩
    have hu : (score 1 x:ℝ) ≤ (j:ℝ)+k := by
      exact_mod_cast (cost 1 x j).trans (Nat.add_le_add_left (hk _ hj) j)
    linarith only [hu,hj',h₆,h₃,(abs_le.mp ht).1,mul_nonneg hr.le hp.le]
  rw [if_neg h,Tag.Event]
  have hpos : 0 ≤ (32+|t|)*r*√(log N) := by positivity
  constructor <;> intro h' <;> linarith only [h',hpos]

theorem checked (hs : Basin.Stable (BasinOf Q))
    (hB : ∀ y, Q y → y≤B) (t : ℝ) : Consistent (Checked Q t) t := by
  intro δ hd
  let r := δ/(32+|t|)
  have hr : 0<r := by unfold r;positivity
  have he : δ = (32+|t|)*r := by unfold r;field_simp
  obtain ⟨u,c,hc,h⟩ := scale hr
  obtain ⟨K,hK,hK'⟩ := finite hB u
  have hl : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hn : Tendsto (fun N : ℕ => N*r) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hr
  have hv := root_log.const_mul_atTop hr
  filter_upwards [h,hl.eventually (eventually_gt_atTop 0),
    hv.eventually (eventually_ge_atTop (1/r)),
    (hl.const_mul_atTop (by positivity : 0<r^2)).eventually (eventually_ge_atTop (1/r)),
    hv.eventually (eventually_ge_atTop (K:ℝ)),
    (hl.const_mul_atTop hc).eventually (eventually_ge_atTop (log ((2:ℝ)^u))),
    hn.eventually (eventually_ge_atTop 1)] with N hf hN h₁ h₂ h₃ h₄ h₅
  let R := fun i => ¬Follows u c r N (i+1)
  let S := fun i => ((i+1:ℕ):ℝ)<N*r
  have hR : mass N R ≤ N*r+1 :=
    (shift_mass ..).trans (add_le_add hf le_rfl)
  apply le_trans (mass_mono (Q:=fun i => R i ∨ S i) le_rfl ?_)
  · apply (mass_or ..).trans
    apply (add_le_add hR (thin N hr)).trans
    rw [he]
    change 1 ≤ N*r at h₅
    linarith only [h₅,show 0 ≤ N*|t| * r by positivity]
  intro i hi hbad
  by_contra hh
  obtain ⟨hR',hS⟩ := not_or.mp hh
  apply hbad
  rw [he]
  exact close_stop hs hK hK' hN hr (by omega) hi (le_of_not_gt hS)
    h₁ h₂ h₃ h₄ (of_not_not hR') t

theorem stop (hs : Basin.Stable (BasinOf Q)) (hB : ∀ y, Q y → y≤B) (t : ℝ) :
    Tendsto (fun N : ℕ => mass N (fun i => Finishes Q (i+1) t) / N) atTop
      (𝓝 (Basin.density (BasinOf Q)*Tag.Phi t)) := by
  have he (x : ℕ) (N : ℕ) :
      (BasinOf Q x ∧ Checked Q t N x) ↔ Finishes Q x t := by
    constructor
    · rintro ⟨h,h'⟩
      rwa [Checked,if_pos h] at h'
    intro h
    have hb : BasinOf Q x := by obtain ⟨j,hj,_⟩ := h;exact ⟨j,hj⟩
    exact ⟨hb,by rwa [Checked,if_pos hb]⟩
  simpa only [he] using within (checked hs hB t) hs

theorem ordinary (t : ℝ) :
    Tendsto (fun N : ℕ => mass N (fun i =>
      ∃ j : ℕ, Prefix.ordinary^[j] (i+1) = 1 ∧
        (j:ℝ) ≤ rate*log (i+1:ℕ)+t*√(log (i+1:ℕ))) / N) atTop
      (𝓝 (Basin.density Basin.ReachesOne*
        (gaussianReal 0 variance).real (Set.Iic t))) :=
  stop (Q:=fun y => y=1) Basin.stable_one (B:=1) (fun _ h => h.le) t

#print axioms stop
#print axioms ordinary
end Bounds.Track
