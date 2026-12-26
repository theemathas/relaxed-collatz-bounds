import Bounds.DensityRare

/-! Balancing a single block size across all scales. For L = log N
we use h ≍ L^(3/7) and an up-count tolerance ≍ L^(-1/7). This
makes the suffix and the excess prefix length both O(L^(6/7))
with a relative exceptional set exp(-Ω(L^(1/7))). -/

noncomputable section
namespace Bounds.Density
open RelaxedCollatz Real Finset Filter
open scoped Classical

/-- A path with every exceptional up confined to a final short segment. -/
def OrdinaryFinish (A : ℝ) (x : ℕ) : Prop :=
  ∃ a b y i j f, Trace x a b y 0 ∧ Trace y i j 1 f ∧
    (a:ℝ)+b ≤ benchmark*log x + A*(rad 7 x)^6 ∧
    (i:ℝ)+j ≤ A*(rad 7 x)^6

private def d : ℝ := log (4/3) / (1+(benchmark+1)*log 3)

private theorem d_pos : 0 < d := by
  have hf := benchmark_pos
  have h3 := log_pos (by norm_num : (1:ℝ)<3)
  exact div_pos (log_pos (by norm_num)) (by positivity)

private theorem margin {u : ℝ} (hu : 1 ≤ u) :
    1+(1+d/u)/2 ≤ (benchmark+u⁻¹)*drift ((1+d/u)/2) := by
  have h0 : 0 < u := by linarith
  have h3 := log_pos (by norm_num : (1:ℝ)<3)
  have hf := benchmark_pos
  have h4 := log_pos (by norm_num : (1:ℝ)<4/3)
  have he : (d/u)*(1+(benchmark+1)*log 3) = u⁻¹*log (4/3) := by
    unfold d
    field_simp
  have hb : benchmark*log (4/3) = 3 := div_mul_cancel₀ _ h4.ne'
  have hi : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
  have hd : 0 ≤ (d/u)*log 3 := mul_nonneg (div_nonneg d_pos.le h0.le) h3.le
  rw [log_four_thirds] at he hb
  unfold drift
  linarith only [he,hb,mul_le_mul_of_nonneg_left hi hd]

private theorem block_length {u : ℝ} (hu : 1 ≤ u) :
    u ≤ (⌈u^3⌉₊:ℝ) ∧ (⌈u^3⌉₊:ℝ) ≤ 2*u^3 := by
  have h3 : u ≤ u^3 := by simpa using pow_le_pow_right₀ hu (by decide : 1 ≤ 3)
  exact ⟨h3.trans (Nat.le_ceil _), by linarith [Nat.ceil_lt_add_one (show 0 ≤ u^3 by linarith)]⟩

theorem absorb_transfer {k : ℕ} (hk : 0 < k) {B c : ℝ} (hb : 0 ≤ B) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ C v : ℝ, 0 ≤ C → C ≤ B → v ≤ -(2*c)*rad k N →
      4*N*(C*log N+1)^3*exp v ≤ N*exp (-c*rad k N) := by
  have hh := (rad_tendsto hk).eventually
    (poly_exp (k*3) (by positivity : 0 < 4*(B+1)^3) hc)
  filter_upwards [hh,(rad_tendsto hk).eventually (eventually_ge_atTop 1)]
    with N hN hu C v h0 hB hv
  let u := rad k N
  have hl := log_nat_nonneg N
  have h1 : 1 ≤ log N := hu.trans (rad_le_log hk hu)
  have h2 : C*log N+1 ≤ (B+1)*u^k := by
    rw [rad_pow hk N]
    linarith only [mul_le_mul_of_nonneg_right hB hl,h1]
  have h3 : 4*(C*log N+1)^3 ≤ exp (c*u) := by
    apply le_trans _ hN
    calc
      _ ≤ 4*((B+1)*u^k)^3 := by gcongr
      _ = _ := by rw [mul_pow,pow_mul,mul_assoc]
  calc
    _ = N*(4*(C*log N+1)^3*exp v) := by ring
    _ ≤ N*(exp (c*u)*exp v) := by gcongr
    _ ≤ _ := by
      rw [← exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact exp_le_exp.mpr (by linarith only [hv])

theorem buffer_large {k : ℕ} (hk : 0 < k) {B : ℝ} (hb : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ (C : ℝ) (h : ℕ), C ≤ B → rad k N ≤ h →
      ⌊C*log N⌋₊ ≤ 2^h := by
  filter_upwards [(rad_tendsto hk).eventually
    (poly_exp k hb (log_pos (by norm_num : (1:ℝ)<2)))] with N hN C h hc hh
  rw [rad_pow hk] at hN
  apply Nat.floor_le_of_le
  push_cast
  have h2 : log 2 * rad k N ≤ h * log 2 :=
    (mul_le_mul_of_nonneg_left hh (log_nonneg (by norm_num : (1:ℝ)≤2))).trans (mul_comm _ _).le
  apply (mul_le_mul_of_nonneg_right hc (log_nat_nonneg N)).trans
  apply (hN.trans (exp_le_exp.mpr h2)).trans
  rw [exp_nat_mul,exp_log (by norm_num)]

private theorem adaptive_bound {K : ℕ}
    (fin : ∀ x, 2 ≤ x → Within x 1 (K * (Nat.log 2 x)^2)) :
    ∀ᶠ N : ℕ in atTop,
      mass N (fun x => 0 < x ∧ ¬ TwoPart true (benchmark+(rad 7 N)⁻¹)
        (K*⌈(rad 7 N)^3⌉₊^2) x) ≤ N*exp (-(d^2/4)*rad 7 N) := by
  have hk : 0 < (7:ℕ) := by decide
  have hf := benchmark_pos
  have hd := d_pos
  have hb : 0 < benchmark+1 := by positivity
  have he : 0 < d^2/4 := by positivity
  filter_upwards [absorb_transfer hk hb.le he, buffer_large hk hb,
    (rad_tendsto hk).eventually (eventually_ge_atTop 1),
    (rad_tendsto hk).eventually (eventually_ge_atTop ((benchmark+1)*log 2))]
    with N hab hbuf hu hlen
  let u := rad 7 N
  let C := benchmark+u⁻¹
  let h := ⌈u^3⌉₊
  have h0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hc : 0 < C := by unfold C; positivity
  have hm : C ≤ benchmark+1 := add_le_add_right (inv_le_one_of_one_le₀ hu) _
  have hh : C*log 2 ≤ h :=
    (mul_le_mul_of_nonneg_right hm (log_nonneg (by norm_num))).trans
      (hlen.trans (block_length hu).1)
  have ht := hbuf C h hm (block_length hu).1
  apply (ordinary_bound fin hc (div_pos hd h0).le (margin hu) hh ht).trans
  apply hab _ _ hc.le hm
  have h' : -(d/u)^2 / 2 * (h:ℝ) ≤ -(d/u)^2 / 2 * u^3 :=
    mul_le_mul_of_nonpos_left (Nat.le_ceil (u^3)) (by have := sq_nonneg (d/u); linarith)
  have iden : -(d/u)^2 / 2 * u^3 = -(2*(d^2/4))*u := by field_simp; ring
  linarith only [h',iden]

private theorem of_adaptive {N K x : ℕ} (hu : 1 ≤ rad 7 N) (hx : 0 < x)
    (hn : x < N) (hl : log N ≤ 2*log x)
    (p : TwoPart true (benchmark+(rad 7 N)⁻¹) (K*⌈(rad 7 N)^3⌉₊^2) x) :
    OrdinaryFinish (256*((K:ℝ)+1)) x := by
  let u := rad 7 N
  have h0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  obtain ⟨a,b,y,e,i,j,f,q,r,he,h,h'⟩ := p
  have he' : e = 0 := he rfl
  subst e
  have hu6 : u^6 ≤ 64*(rad 7 x)^6 := by
    have h6 := pow_le_pow_left₀ h0.le (rad_compare (k:=7) (by decide) hl) 6
    rw [mul_pow] at h6
    norm_num at h6
    exact h6
  refine ⟨a,b,y,i,j,f,q,r,?_,?_⟩
  · have ht : u⁻¹*log x ≤ u^6 := by
      have h7 : log N = u*u^6 := by rw [← pow_succ',rad_pow (by decide : 0<7)]
      rw [inv_mul_le_iff₀ h0,← h7]
      exact log_le_log (by exact_mod_cast hx) (Nat.cast_le.mpr hn.le)
    rw [add_mul] at h
    have hk : (1:ℝ) ≤ K+1 := by simp
    linarith only [h,ht,hu6,show 0 ≤ (rad 7 x)^6 by positivity,
      mul_le_mul_of_nonneg_right hk (show 0 ≤ (rad 7 x)^6 by positivity)]
  · have h2 : (i:ℝ)+j ≤ K*(⌈u^3⌉₊:ℝ)^2 := by exact_mod_cast h'
    calc
      _ ≤ K*(2*u^3)^2 := h2.trans (by gcongr; exact (block_length hu).2)
      _ = 4*K*u^6 := by ring
      _ ≤ 4*K*(64*(rad 7 x)^6) := mul_le_mul_of_nonneg_left hu6 (by positivity)
      _ ≤ _ := by linarith only [show 0 ≤ (rad 7 x)^6 by positivity]

/-- Quadratic worst-case cost suffices for a quantitative density-one
bound with ordinary-prefix coefficient 3/log(4/3). -/
theorem ordinary_of_quadratic {K : ℕ}
    (fin : ∀ x, 2 ≤ x → Within x 1 (K * (Nat.log 2 x)^2)) :
    ∃ A : ℝ, 0 < A ∧ Rare 7 (fun x => ¬ OrdinaryFinish A x) := by
  have hd := d_pos
  have he : 0 < d^2/4 := by positivity
  refine ⟨256*((K:ℝ)+1),by positivity,rare_of_large (by decide) he ?_⟩
  filter_upwards [adaptive_bound fin,(rad_tendsto (by decide : 0<7)).eventually
    (eventually_ge_atTop 1)] with N hN hu
  apply le_trans _ hN
  apply mass_mono le_rfl
  intro x hx h
  have hp : 0 < x := by
    by_contra! h0
    have he' : 1 ≤ log N := hu.trans (rad_le_log (by decide) hu)
    have hz : x = 0 := by omega
    have hlog := h.1
    rw [hz,Nat.cast_zero,log_zero] at hlog
    linarith
  exact ⟨hp,fun q => h.2 (of_adaptive hu hp hx h.1 q)⟩

end Bounds.Density
