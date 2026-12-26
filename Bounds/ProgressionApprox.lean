import Bounds.ProgressionBasic
import Bounds.DensityMean

/-! One rational grid for three regimes. When the slope A/D is at most
one, take numerator one. At low precision use the exact fraction.
Otherwise use pigeonholing and eliminate small denominators by the
assumed separation. -/

namespace Bounds.Progression
open Finset

variable {A D m N p q H d : ℕ}

structure Approx (A D m N p q : ℕ) : Prop where
  cop : Nat.Coprime p q
  low : m ≤ q
  high : q ≤ N
  fit : Nat.dist (q*A) (p*(D*m))*q ≤ D*m

theorem short_slope (hA : 0 < A) (h : A ≤ D) (hm : D*m ≤ A*N) :
    Approx A D m N 1 (D*m/A) := by
  have hi : A*(D*m/A) ≤ D*m := Nat.mul_div_le _ _
  refine ⟨Nat.coprime_one_left _,(Nat.le_div_iff_mul_le hA).mpr ?_,?_,?_⟩
  · rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ h
  · apply Nat.le_of_mul_le_mul_left _ hA
    exact hi.trans hm
  rw [one_mul,Nat.mul_comm (D*m/A) A,Nat.dist_eq_sub_of_le hi]
  have h' : D*m-A*(D*m/A) ≤ A := by
    have := Nat.mod_add_div (D*m) A
    have := Nat.mod_lt (D*m) hA
    omega
  exact (Nat.mul_le_mul_right _ h').trans hi

theorem same_cell {x y : ℕ} (hd : 0 < d) (h : x/d = y/d) :
    Nat.dist x y ≤ d := by
  have h₁ := Nat.mod_add_div x d
  rw [h] at h₁
  have h₂ := Nat.mod_add_div y d
  have := Nat.mod_lt x hd
  have := Nat.mod_lt y hd
  unfold Nat.dist
  omega

theorem pair {x y : ℕ} (hd : 0 < d) (hxy : x < y) (hy : y ≤ H)
    (h : (x*A%m)/d = (y*A%m)/d) :
    ∃ p q : ℕ, 0 < q ∧ q ≤ H ∧ Nat.dist (q*A) (p*m) ≤ d := by
  refine ⟨y*A/m-x*A/m,y-x,by omega,by omega,?_⟩
  have h₁ := Nat.mod_add_div (x*A) m
  have h₂ := Nat.mod_add_div (y*A) m
  have he : (y-x)*A+(x*A%m) = (y*A/m-x*A/m)*m+(y*A%m) := by
    rw [Nat.mul_comm (y*A/m-x*A/m),Nat.sub_mul,Nat.mul_sub]
    have hl := Nat.mul_le_mul_right A hxy.le
    have hh := Nat.mul_le_mul_left m (Nat.div_le_div_right (c:=m) hl)
    omega
  rw [Nat.dist_eq_intro he]
  exact same_cell hd h.symm

theorem pigeonhole (A : ℕ) (hd : 0 < d) (hH : 0 < H) (he : m = H*d) :
    ∃ p q : ℕ, 0 < q ∧ q ≤ H ∧ Nat.dist (q*A) (p*m) ≤ d := by
  have hh : 0 < m := he.symm ▸ Nat.mul_pos hH hd
  let F := fun i => (i*A%m)/d
  have h : Set.MapsTo F (↑(range (H+1))) (↑(range H)) :=
    fun i _ => mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr
      (he ▸ Nat.mod_lt (i*A) hh))
  obtain ⟨x,hx,y,hy,hn,hf⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : #(range H) < #(range (H+1))) h
  rcases lt_or_gt_of_ne hn with h|h
  · exact pair hd h (Nat.le_of_lt_succ (mem_range.mp hy)) hf
  exact pair hd h (Nat.le_of_lt_succ (mem_range.mp hx)) hf.symm

theorem reduce (hq : 0 < q) (h : Nat.dist (q*A) (p*m) ≤ d) :
    ∃ r s : ℕ, Nat.Coprime r s ∧ 0 < s ∧ s ≤ q ∧ Nat.dist (s*A) (r*m) ≤ d := by
  let g := p.gcd q
  have hg : 0 < g := Nat.gcd_pos_of_pos_right p hq
  have hl : g ≤ q := Nat.le_of_dvd hq (Nat.gcd_dvd_right ..)
  refine ⟨p/g,q/g,Nat.coprime_div_gcd_div_gcd hg,
    Nat.div_pos hl hg,Nat.div_le_self _ _,?_⟩
  have hh : g*Nat.dist (q/g*A) (p/g*m) ≤ d := by
    rw [← Nat.dist_mul_left,←mul_assoc,←mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right ..),Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
    exact h
  exact (Nat.le_mul_of_pos_left _ hg).trans hh

theorem choose {M R a t h : ℕ} (hs : Separate M R) (ha : a ≤ R) (ht : t+h ≤ R)
    (hh : h ≤ M/20) (hl : 2^t ≤ 3^a*2^(M-h)) :
    ∃ p q, Approx (3^a) (2^t) (2^h) (2^M) p q := by
  by_cases h₁ : 3^a ≤ 2^t
  · refine ⟨_,_,short_slope (by positivity) h₁ ?_⟩
    have h₂ := Nat.mul_le_mul_right (2^h) hl
    rwa [Nat.mul_assoc,Nat.pow_sub_mul_pow _ (by omega : h ≤ M)] at h₂
  by_cases h₂ : t+h ≤ M
  · have hco : Nat.Coprime (3^a) (2^t*2^h) := by
      rw [←pow_add]
      exact ((by decide : Nat.Coprime 3 2).pow_left a).pow_right _
    refine ⟨_,_,hco,?_,?_,?_⟩
    · exact Nat.le_mul_of_pos_left _ (by positivity)
    · rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) h₂
    rw [Nat.mul_comm _ (3^a),Nat.dist_self,zero_mul]
    exact Nat.zero_le _
  let H := 2^(M/4)
  let d := 2^(t+h-M/4)
  have hh' : 0 < H := by unfold H; positivity
  have hd : 0 < d := by unfold d; positivity
  have he : 2^(t+h) = H*d := by
    unfold H d
    rw [←pow_add,show M/4 + (t+h-M/4) = t+h by omega]
  obtain ⟨p,q,hq,hq',he₁⟩ := pigeonhole (3^a) hd hh' he
  obtain ⟨r,s,hco,hp,hpq,he₂⟩ := reduce hq he₁
  have hfit : Nat.dist (s*3^a) (r*2^(t+h))*H ≤ 2^(t+h) := by
    exact (Nat.mul_le_mul_right H he₂).trans (by rw [mul_comm]; exact he.ge)
  have hpos : 0 < r := by
    by_contra! hr
    rw [Nat.eq_zero_of_le_zero hr,zero_mul,Nat.dist_zero_right,pow_add] at hfit
    have hlt : 2^t < s*3^a := lt_of_lt_of_le (lt_of_not_ge h₁) (Nat.le_mul_of_pos_left _ hp)
    have hle : 2^h ≤ H := Nat.pow_le_pow_right (by decide) (by omega)
    exact hfit.not_gt ((Nat.mul_lt_mul_of_pos_right hlt (by positivity : 0 < 2^h)).trans_le
      (Nat.mul_le_mul_left _ hle))
  have hs' : 2^(M/10) < s :=
    lt_of_not_ge fun hsmall => hfit.not_gt (hs a (t+h) r s ha ht (by omega) hpos hp hsmall)
  refine ⟨r,s,hco,?_,?_,?_⟩
  · exact (Nat.pow_le_pow_right (by decide) (by omega : h ≤ M/10)).trans hs'.le
  · exact le_trans (hpq.trans hq') (Nat.pow_le_pow_right (by decide) (by omega : M/4 ≤ M))
  rw [←pow_add]
  exact (Nat.mul_le_mul_left _ (hpq.trans hq')).trans hfit

end Bounds.Progression
