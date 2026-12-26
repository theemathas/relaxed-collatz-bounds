import Bounds.LadderReturnStep

/-!
# Linear total error over a chain of separated crossings
-/

noncomputable section
namespace Bounds.Rejoin
open RelaxedCollatz Density Speed Finset

variable {x y a b z i n k p j t m E : ℕ} {w : ℕ → ℚ}

theorem chain (r : Runs x (best i x+p) (i+k) y) (q : Runs y a (n-k) z)
    (hk : k≤n) (ht : p+a≤t)
    (hu : ∀ j<m, w j ≤ ratio (p+a) n)
    (hs : ∀ j:ℕ, j+1<m → 2*w j ≤ w (j+1))
    (hr : 0<m → ratio p k ≤ w 0)
    (he : 0<m → ratio p k*y ≤ value x (best i x) i + w 0*E) :
    ∃ U : ℕ → ℕ, (∀ j ∈ range m, Cross x i n t (w j) (U j)) ∧
      (∑ j ∈ range m, U j) ≤ 2*E+4*a+2*m := by
  induction m generalizing p k y a w E with
  | zero => exact ⟨fun _ => 0,by simp,by simp⟩
  | succ m ih =>
    have h₁ := hu 0 (by omega)
    rw [←Nat.add_sub_of_le hk,ratio_append] at h₁
    obtain ⟨j,b,v,l,hj,hb,p',q',ha,hlo,hhi,hbnd⟩ :=
      next_level q (ratio_pos p k) (hr (by omega)) h₁
    let D := E+2*j
    have he' : ratio (p+j) (k+b)*v ≤ value x (best i x) i + w 0*D := by
      rw [ratio_append]
      unfold D
      push_cast
      linarith only [he (by omega),hbnd]
    have rr : Runs x (best i x+(p+j)) (i+(k+b)) v := by
      rw [←Nat.add_assoc,←Nat.add_assoc]
      exact r.append p'
    have qq : Runs v l (n-(k+b)) z := by rw [←Nat.sub_sub];exact q'
    have gate : Cross x i n t (w 0) D := by
      rw [←ratio_append] at hlo hhi
      exact ⟨_,_,_,by omega,by omega,hlo,hhi,lower_gate rr,he',fun h => above rr (by omega),
        (best_le qq).trans (by omega),rr⟩
    let D' := (D+1)/2
    have hr' : 0<m → ratio (p+j) (k+b) ≤ w 1 := by
      intro hm
      rw [ratio_append]
      exact hhi.trans (hs 0 (by omega))
    have he'' : 0<m → ratio (p+j) (k+b)*v ≤ value x (best i x) i+w 1*D' := by
      intro hm
      have h₂ : (D:ℚ) ≤ 2*D' := by
        exact_mod_cast (show D≤2*D' by unfold D';omega)
      have hw : 0≤w 0 := (ratio_pos p k).le.trans (hr (by omega))
      apply he'.trans
      linarith only [mul_le_mul_of_nonneg_left h₂ hw,
        mul_le_mul_of_nonneg_right (hs 0 (by omega)) (Nat.cast_nonneg (α:=ℚ) D')]
    obtain ⟨U,hU,hU'⟩ := ih (w:=fun i => w (i+1)) rr qq (by omega) (by omega)
      (fun i hi => by
        dsimp
        rw [show p+j+l=p+a by omega]
        exact hu (i+1) (by omega)) (fun i hi => hs (i+1) (by omega)) hr' he''
    let W : ℕ → ℕ := fun i => if i=0 then D else U (i-1)
    have hw (i : ℕ) : W (i+1) = U i := by simp [W]
    have hw₀ : W 0 = D := by simp [W]
    refine ⟨W,?_,?_⟩
    · intro i hi
      cases i with
      | zero => rw [hw₀];exact gate
      | succ i =>
        rw [hw]
        exact hU i (mem_range.mpr (by have := mem_range.mp hi;omega))
    rw [sum_range_succ']
    simp_rw [hw,hw₀]
    unfold D' at hU'
    unfold D at *
    omega

theorem crossings : Crossings := by
  obtain ⟨K,hK⟩ := cap
  refine ⟨2*K+6,?_⟩
  intro n t i x m w ht h hu hs
  by_cases hm : m=0
  · subst m
    exact ⟨fun _ => 0,by simp,by simp⟩
  have htn : t+2*m ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by
    rw [pow_add]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) _)) ht)
  obtain ⟨z,g⟩ := best_run (i+n) x
  obtain ⟨a,b,y,p,q,ha⟩ := split_down g (Nat.le_add_right i n)
  rw [Nat.add_sub_cancel_left] at q
  have hA : best i x ≤ a := best_le p
  let r := a-best i x
  have he : best i x+r=a := Nat.add_sub_of_le hA
  have h₀ : r+b ≤ t := by omega
  have hh (j : ℕ) (hj : j<m) : w j ≤ ratio (r+b) n := by
    apply (hu j hj).2.trans
    rw [ratio,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast (Nat.mul_le_mul_right (2^(2*m))
      (Nat.pow_le_pow_right (by decide : 0<3) h₀)).trans ht
  have h₁ : ratio r 0 ≤ 1 := by
    rw [ratio,pow_zero,div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have h₂ := start_cap (p:=r) (i:=i) (x:=x) (hK _ _ _ _ p)
  rw [←he] at p
  obtain ⟨U,hU,hU'⟩ := chain (k:=0) (n:=n) (E:=K) p q (Nat.zero_le _) h₀ hh hs
    (fun h => h₁.trans (hu _ h).1)
    (fun h => h₂.trans (add_le_add_right (le_mul_of_one_le_left
      (Nat.cast_nonneg _) (hu _ h).1) _))
  refine ⟨U,hU,hU'.trans ?_⟩
  rw [add_mul]
  have hk : 2*K ≤ 2*K*n := Nat.le_mul_of_pos_right _ (by omega)
  omega

#print axioms crossings
end Bounds.Rejoin
