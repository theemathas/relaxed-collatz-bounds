import Bounds.LadderRatioWeightedDet
import Bounds.RatioStride

/-!
# Avoidance with a degree and height weighted threshold

The allowed accuracy exponent of an irreducible is proportional
to its own degree and own coefficient height in bits. Both costs
are additive up to the passage from Mahler measure to height.
-/

namespace Bounds.Ratio.Weighted
open Polynomial

def cost (F d n h : ℕ) : ℕ := 20 * (F*n + d*h)

def Hit (F d : ℕ) (x : ℚ) (p : ℤ[X]) : Prop :=
  p.natDegree ≤ d ∧ ∃ h ≤ F, Tiny h p.natDegree (cost F d p.natDegree h) x p

variable {F d H K m n : ℕ} {p q : ℤ[X]} {x : ℚ}

private theorem budget (hF : d ≤ F)
    (hm : 0 < m) (hn₀ : 0 < n) (hn : n ≤ d) (hk : K ≤ F) :
    2*d+((K+2*n+n+1)*m+(H+2*m+m+1)*n+1) ≤ cost F d m H := by
  have h₁ : d ≤ F*m := hF.trans (Nat.le_mul_of_pos_right _ hm)
  have h₂ : 1 ≤ F := by omega
  unfold cost
  linarith only [Nat.mul_le_mul_right m hk, Nat.mul_le_mul_right m (hn.trans hF),
    Nat.mul_le_mul_left H hn, h₁, hn, h₂, hn₀,
    (Nat.le_mul_of_pos_left m h₂), Nat.zero_le (d*H)]

private theorem weaken {x : ℚ} {e b : ℕ} (he : b ≤ e)
    (hx : 2^e * |x| < 1) : 2^b * |x| < 1 :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) he) (abs_nonneg _)).trans_lt hx

private theorem base (hp : Hit F d x p) : Tiny F d 0 x p := by
  obtain ⟨hd,h,hH,hp⟩ := hp
  exact ⟨fun i => (hp.small i).trans (pow_le_pow_right₀ (by norm_num) hH),
    hp.irr,hp.pos,hd,weaken (Nat.zero_le _) hp.value⟩

private theorem proportional (hF : d ≤ F)
    (hp : Tiny (H+2*m) m (cost F d m H) x p)
    (hq : Tiny (K+2*n) n (cost F d n K) x q)
    (hm : m ≤ d) (hn : n ≤ d) (hh : H ≤ F) (hk : K ≤ F)
    (hx : |x| ≤ 4) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ i, (p.coeff i:ℚ) * c = (q.coeff i:ℚ) := by
  have h₀ : 0 < m := hp.pos.trans_le hp.deg
  have h₁ : 0 < n := hq.pos.trans_le hq.deg
  let E := (K+2*n+n+1)*m+(H+2*m+m+1)*n+1
  have hp' := hp.deg
  have hq' := hq.deg
  have hE : (K+2*n+q.natDegree+1)*p.natDegree +
      (H+2*m+p.natDegree+1)*q.natDegree < E := by
    exact Nat.lt_succ_of_le (Nat.add_le_add
      (Nat.mul_le_mul (by omega) hp.deg) (Nat.mul_le_mul (by omega) hq.deg))
  have ep : 2*d+E ≤ cost F d m H := budget hF h₀ h₁ hn hk
  have eq : 2*d+E ≤ cost F d n K := by
    unfold E
    rw [add_comm ((K+2*n+n+1)*m)]
    exact budget hF h₁ h₀ hm hh
  have hc := collide hp.pos hp.small hq.small (hp.deg.trans hm) (hq.deg.trans hn)
    hx (weaken ep hp.value) (weaken eq hq.value) hE
  have hd : rat p ∣ rat q := by
    by_contra h
    exact hc (hp.irr.coprime_iff_not_dvd.mpr h)
  obtain ⟨u,hu⟩ := ((hq.irr.dvd_iff.mp hd).resolve_left hp.irr.not_isUnit).symm
  obtain ⟨c,hc,ce⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← ce] at hu
  refine ⟨c,hc.ne_zero,fun i => ?_⟩
  simpa only [coeff_mul_C,coeff_rat] using congrArg (fun f : ℚ[X] => f.coeff i) hu

private theorem step (hF : d ≤ F) {y : ℚ} {a : ℤ}
    (hp : Hit F d x p) (hq : Hit F d y q)
    (hx : 1 ≤ x) (hx' : x ≤ 3) (hy : y = a*(x/2)) (ha : a ≠ 0)
    (ha' : |a| ≤ 4) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ i, (p.coeff i:ℚ) * 2^i * c = (q.coeff i:ℚ) * (a:ℚ)^i := by
  obtain ⟨hm,H,hh,hp⟩ := hp
  obtain ⟨hn,K,hk,hq⟩ := hq
  rw [hy] at hq
  have he : Tiny H p.natDegree (cost F d p.natDegree H) ((2:ℤ)*(x/2)) p := by
    simpa only [show ((2:ℤ):ℚ)*(x/2) = x by push_cast; ring] using hp
  obtain ⟨c,hc,h⟩ := proportional hF
    (he.expand (by decide) (by decide)) (hq.expand ha ha') hm hn hh hk
    (by rw [abs_le]; constructor <;> linarith)
  refine ⟨c,hc,fun i => ?_⟩
  have eq := h i
  simp only [dilate, comp_C_mul_X_coeff, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at eq
  exact eq

/-- The threshold for each test polynomial depends on its own size. -/
theorem stride {k : ℕ} (v₀ : ℕ) (hF : d ≤ F) (hk : 2*F < k) :
    ∃ v t : ℕ, v₀ ≤ v ∧ v ≤ v₀+k ∧ 1 ≤ (3:ℚ)^t / 2^v ∧ (3:ℚ)^t / 2^v ≤ 3 ∧
      ¬ ∃ p, Hit F d ((3:ℚ)^t / 2^v) p := by
  obtain ⟨i,hi,h⟩ := avoid_of_step (r:=fun j => stepRatio (v₀+j)) (P:=Hit F d)
    (fun _ => stepRatio_bounds _) (fun j => by
      simp only [← Nat.add_assoc]
      exact stepRatio_next _) base (step hF) hk
  exact ⟨v₀+i,index (v₀+i),Nat.le_add_right ..,Nat.add_le_add_left hi _,
    (stepRatio_bounds _).1, (stepRatio_bounds _).2,h⟩

end Bounds.Ratio.Weighted
