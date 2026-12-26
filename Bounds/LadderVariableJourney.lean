import Bounds.LadderVariableStep
import Bounds.DensityTransfer

/-! Test every sufficiently long ordinary block at all short reachable
marks. On success the least endpoint allowed by the telescoping bound
must lie below the terminal cutoff. -/

noncomputable section
namespace Bounds.Variable
open Real Density Finset
open scoped Classical

variable {M R : ℝ} {T x y b e : ℕ}

def Dangerous (M : ℝ) (T x : ℕ) : Prop :=
  ∃ b ≤ T, 10000*M ≤ b ∧ T ≤ 2^b ∧ Hit (High b (deviation M b)) T (2^b) x

theorem danger_mass (hm : 1 ≤ M) (N T : ℕ) :
    mass N (Dangerous M T) ≤ 4*N*((T:ℝ)+1)^4 * exp (-M/2) := by
  let Q (b x : ℕ) := 10000*M ≤ b ∧ T ≤ 2^b ∧ Hit (High b (deviation M b)) T (2^b) x
  have h (b : ℕ) : mass N (Q b) ≤ 4*N*((T:ℝ)+1)^3 * exp (-M/2) := by
    by_cases hp : 10000*M ≤ b ∧ T ≤ 2^b
    · have hb : 0 < (b:ℝ) := by linarith only [hm,hp.1]
      have ht : -(deviation M b ^ 2 / 2) * b = -M/2 := by
        rw [deviation,Real.sq_sqrt (div_nonneg (zero_le_one.trans hm) hb.le)]
        field_simp
      apply le_trans (mass_mono le_rfl (fun _ _ hx => hx.2.2))
      apply mass_hit (by positivity) hp.2 (exp_pos _).le
      intro y
      simpa only [ht,Nat.cast_pow,Nat.cast_ofNat] using
        mass_high b y (show 0 ≤ deviation M b from sqrt_nonneg _)
    rw [mass_zero (fun _ _ hx => hp ⟨hx.1,hx.2.1⟩)]
    positivity
  apply le_trans (mass_bind (H:=T+1) Q (fun _ _ hx => by
    obtain ⟨b,hb,hs⟩ := hx
    exact ⟨b,Nat.lt_succ_of_le hb,hs⟩) (fun b _ => h b))
  push_cast
  exact le_of_eq (by ring)

private theorem choose_horizon (hm : 1 ≤ M) (hT : (T:ℝ) ≤ exp M)
    (hx : log y ≤ T) (hy : 30000*M < log y) :
    ∃ b ≤ T, 10000*M ≤ b ∧ T ≤ 2^b ∧ 2*(2^b) ≤ y ∧
      2*(b:ℝ) ≤ log y ∧ log y ≤ 3*b := by
  let b := ⌊log y/2⌋₊
  have h₁ : (b:ℝ) ≤ log y/2 := Nat.floor_le (by linarith)
  have h₂ : log y/2 < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have hb : 10000*M ≤ b := by linarith
  have hp : 0 < y := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hy
    linarith
  have h₃ : 1/20 ≤ log 2 := by
    have h := beta_lower
    unfold β at h
    linarith only [h,log_nonneg (by norm_num : (1:ℝ)≤3)]
  have h₄ : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  refine ⟨b,?_,hb,?_,?_,by linarith,by linarith⟩
  · exact_mod_cast (show (b:ℝ) ≤ T by linarith)
  · apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_pow,Nat.cast_ofNat]
    apply hT.trans
    rw [←log_le_log_iff (exp_pos M) (by positivity),log_exp,log_pow]
    linarith only [hm,hb,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg b)]
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_pow]
  linarith only [h₁,h₄,hy,hm,mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg b)]

def Travel (x e : ℕ) (M R : ℝ) (y : ℕ) : Prop :=
  ∃ a b f, Mark x a b y f ∧ f ≤ e ∧ y ≤ x ∧
    (a:ℝ)+b+slack M y ≤ R

theorem arrive (hm : 1 ≤ M) (hT : (T:ℝ) ≤ exp M) (hx : 0 < x)
    (hx' : log x ≤ T) (hR : R ≤ T) (hs : ∃ y, Travel x e M R y)
    (hg : ¬ Dangerous M T x) :
    ∃ y, Travel x e M R y ∧ log y ≤ 30000*M := by
  let y := Nat.find hs
  refine ⟨y,Nat.find_spec hs,?_⟩
  by_contra! hy
  obtain ⟨a,b,f,p,hf,hyx,hc⟩ := Nat.find_spec hs
  have hpos : 0 < y := p.path.pos hx
  have hyt := (log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hyx)).trans hx'
  obtain ⟨u,hu,hu',ht,hy',h₁,h₂⟩ := choose_horizon hm hT hyt hy
  have hab : a+b ≤ T := by
    have hh : 0 ≤ slack M y := add_nonneg (mul_nonneg rate_pos.le (log_nat_nonneg _))
      (by positivity)
    exact_mod_cast (show (a:ℝ)+b ≤ T by
      linarith only [hc,hR,show 0 ≤ slack M (Nat.find hs) from hh])
  have h : ¬ High u (deviation M u) y :=
    fun q => hg ⟨u,hu,hu',ht,a,b,y,f,p,hab,hy',q⟩
  obtain ⟨i,j,z,p',hz,ht'⟩ := ordinary hpos hm hu' h₁ h₂ h
  apply hz.not_ge
  apply Nat.find_min' hs
  refine ⟨_,_,_,p.append p',by omega,hz.le.trans hyx,?_⟩
  change (a:ℝ)+b+slack M y ≤ R at hc
  push_cast
  linarith only [hc,ht']

end Bounds.Variable
