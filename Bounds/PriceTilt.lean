import Bounds.PriceActive
import Bounds.LadderPriceRecordVerified
import Bounds.SpeedCountBlocks

/-! Exponential lower deviations for optimal priced ups to a prescribed
number of halvings. The score is tilted so that earlier ups contribute
a bounded shift at every first passage. -/

noncomputable section
namespace Bounds.Price
open RelaxedCollatz Density Real Finset Filter
open Speed (span width sites chunks)
open scoped Classical

variable {r c p : ℝ} {C A B a b k H m n x y e : ℕ}

theorem tests (hr : 0 ≤ r) (hc : 2 ≤ c) (hC : 2*c*(1+r) ≤ C)
    (hB : 0 < B) (hH : 0 < H) (hk : 1000 ≤ k)
    (hn : n=k*H) (hA : A=16*H*B*span C)
    (hpath : Trace x a b y e) (ha : a ≤ B*m*n)
    (hm : (m+span C)*n+ticks r c a e ≤ b) :
    Many B 2 (m*k) (Flat r c H) x ∨
    Many B (8*H) m (Busy r c n A H (width C A*n)) x := by
  obtain ⟨f,g,h⟩ := marks hr hc hpath hm
  rcases chunks h.mono (fun i => (h.le i).trans ha) hH
    (by unfold span; omega : 0 < span C) hB hk hn hA with hp|hp
  · left
    apply flat_of_pure h hH _ _ hp
    · rw [mul_assoc,← hn]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
    · rwa [← mul_assoc B, mul_assoc (B*m), ← hn]
  right
  exact many_busy hr hc hC (by
    rw [hn]
    exact le_trans (by omega : 14 ≤ k) (Nat.le_mul_of_pos_right _ hH)) h ha hp

def Under (t p : ℝ) (b x : ℕ) := Price.A t b x ≤ p*b

theorem under_scale {g p : ℝ} (hr : 0 ≤ r) (hc : 2 ≤ c)
    (hg : 0 < g) (hcg : c*p+g ≤ 1)
    (hn : 0 < n) (hB : 0 < B) (hb : 2 ≤ g*B) (h : Under r p b x)
    (heq : Price.A r b x = a+r*e) (hm : span C ≤ b/(B*n)) :
    let m := b/(B*n)
    a ≤ (2*B)*m*n ∧ (m+span C)*n+ticks r c a e ≤ b ∧
      b ≤ (2*B)*m*n := by
  let m := b/(B*n)
  have he : b ≤ (2*B)*m*n := by
    have h₁ : 1 ≤ m := by unfold m; unfold span at hm; omega
    calc
      b ≤ B*n*(m+1) := (Nat.lt_mul_div_succ _ (by positivity)).le
      _ ≤ B*n*(2*m) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have ha : (a:ℝ) ≤ b :=
    (le_add_of_nonneg_right (mul_nonneg hr (Nat.cast_nonneg e))).trans
      (heq.symm.trans_le (A_bound r hr b x))
  refine ⟨(Nat.cast_le.mp ha).trans he,?_,he⟩
  have hle : B*n*m ≤ b := Nat.mul_div_le _ _
  have h' : (m:ℝ) ≥ span C := by exact_mod_cast hm
  have h'' : (B:ℝ)*n*m ≤ b := by exact_mod_cast hle
  have hp' : (a:ℝ)+r*e ≤ p*b := heq.symm.trans_le h
  have hl : (↑((m+span C)*n):ℝ) ≤ g*b := by
    calc
      _ ≤ 2*(m:ℝ)*n := by push_cast; nlinarith
      _ ≤ g*B*m*n := by gcongr
      _ ≤ _ := by
        rw [show g*B*m*n = g*(B*n*m) by ring]
        exact mul_le_mul_of_nonneg_left h'' hg.le
  have hu : c*((a:ℝ)+r*e) + (↑((m+span C)*n):ℝ) ≤ b := by
    linarith only [mul_le_mul_of_nonneg_left hp' (by linarith : 0 ≤ c),
      mul_le_mul_of_nonneg_right hcg (Nat.cast_nonneg b),hl]
  have hl' : (m+span C)*n ≤ b := by
    have hc' : 0 < c := by linarith
    exact_mod_cast (le_add_of_nonneg_left (by positivity : 0 ≤ c*((a:ℝ)+r*e))).trans hu
  unfold ticks
  apply (Nat.add_le_add_left _ _).trans_eq (Nat.add_sub_of_le hl')
  apply Nat.ceil_le.mpr
  rw [Nat.cast_sub hl']
  linarith

private theorem absorb_two {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hk : 0 < k) (hn : 0 < n) (hB : 0 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ b : ℕ in atTop,
      let m := b/(B*n)
      exp (-t*(m*k:ℕ)) + exp (-u*m) ≤ exp (-ε*b) := by
  let w := min t u
  have hw : 0 < w := lt_min ht hu
  let ε := w/(4*B*n)
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,he,?_⟩
  filter_upwards [eventually_ge_atTop (B*n),
    (tendsto_natCast_atTop_atTop.const_mul_atTop he).eventually
      (eventually_ge_atTop (1:ℝ))] with b hb hh
  let m := b/(B*n)
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa)
  have hm' : (b:ℝ) ≤ 2*B*n*m := by
    exact_mod_cast ((Nat.lt_mul_div_succ b (by positivity : 0 < B*n)).le.trans
      ((Nat.mul_le_mul_left (B*n) (by omega : m+1 ≤ 2*m)).trans_eq
        (by ring : B*n*(2*m) = 2*B*n*m)))
  have h1 : 2*ε*b ≤ w*m := by
    unfold ε
    field_simp
    linarith only [hm']
  have h2 : 2*ε*b ≤ t*(m*k:ℕ) :=
    h1.trans (mul_le_mul (min_le_left ..) (by exact_mod_cast Nat.le_mul_of_pos_right m hk)
      (by positivity) ht.le)
  have h3 : 2*ε*b ≤ u*m :=
    h1.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity))
  refine (add_le_add (exp_le_exp.mpr (by linarith only [h2] : -t*(m*k:ℕ) ≤ -(2*ε*b)))
    (exp_le_exp.mpr (by linarith only [h3] : -u*m ≤ -(2*ε*b)))).trans ?_
  rw [← two_mul]
  calc
    _ ≤ exp (ε*b) * exp (-(2*ε*b)) := mul_le_mul_of_nonneg_right
      (by linarith only [hh,add_one_le_exp (ε*b)]) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- Lower deviations on arbitrarily long words using an arbitrary
additional precision beyond the observation horizon. -/
theorem under_bound (hr : 0 ≤ r) (hp : 0 < p) (hp' : p < μ r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ b : ℕ in atTop, ∀ᶠ D : ℕ in atTop,
      mass (2^D) (Under r p b) ≤ (2:ℝ)^D * exp (-ε*b) := by
  obtain ⟨q,hq,hq'⟩ := exists_between hp'
  have hq₀ := hp.trans hq
  let c := 1/q
  have hc : 2 ≤ c := (le_div_iff₀ hq₀).mpr (by linarith [μ_half r hr])
  have hμ : 1/c < μ r := by simpa [c] using hq'
  let g := 1-c*p
  have hg : 0 < g := sub_pos.mpr (by
    unfold c
    rw [one_div,← div_eq_inv_mul]
    exact (div_lt_one hq₀).mpr hq)
  obtain ⟨B,hB'⟩ := exists_nat_gt (2/g)
  have hB : 0 < B := by exact_mod_cast lt_trans (by positivity : (0:ℝ) < 2/g) hB'
  have hb : 2 ≤ g*B := by rw [mul_comm]; exact ((div_lt_iff₀ hg).mp hB').le
  let C := ⌈2*c*(1+r)⌉₊
  obtain ⟨H,hH,t,ht,hflat⟩ := flat_rare hr hc (2*B)
  let A := 16*H*(2*B)*span C
  obtain ⟨u,hu,hbusy⟩ := busy_rare hr hc hμ C A (2*B) hH
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbusy
  let k := N+1000
  let n := k*H
  have hk : 1000 ≤ k := by unfold k; omega
  have hn : 0 < n := mul_pos (by omega) hH
  have hnb : N ≤ n := (show N ≤ k by unfold k; omega).trans (Nat.le_mul_of_pos_right _ hH)
  obtain ⟨ε,he,hdecay⟩ := absorb_two ht hu (by omega : 0 < k) hn hB
  refine ⟨ε,he,?_⟩
  filter_upwards [hdecay,eventually_ge_atTop (span C*(B*n))] with b hd hb'
  let m := b/(B*n)
  have hm : span C ≤ m := (Nat.le_div_iff_mul_le (by positivity)).mpr hb'
  filter_upwards [hflat (m*k),hN n hnb m] with D hf hg'
  let P := Many (2*B) 2 (m*k) (Flat r c H)
  let Q := Many (2*B) (8*H) m (Busy r c n A H (width C A*n))
  have h (x : ℕ) (hx : Under r p b x) : P x ∨ Q x := by
    obtain ⟨a,y,e,hp,he⟩ := A_run r hr b x
    obtain ⟨ha,heq,_⟩ := under_scale hr hc hg (by unfold g; linarith) hn hB hb hx he hm
    exact tests hr hc (Nat.le_ceil _) (by positivity) hH hk rfl rfl hp ha heq
  refine (mass_mono le_rfl (fun x _ hx => h x hx)).trans ((mass_or (2^D) P Q).trans ?_)
  apply (add_le_add hf hg').trans
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

end Bounds.Price
