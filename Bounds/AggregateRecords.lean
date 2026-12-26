import Bounds.DensityCrossing

/-! Repeated first crossings of slope 1/2. At every marked cut
an old affine error is at least halved and the additional error
is bounded by the number of ups since the previous mark. -/

noncomputable section
namespace Bounds.Aggregate
open Density Real Finset
open scoped Classical

/-- A split after j halvings, with the intermediate state within 200
above the image of the original baseline X under the linear part. -/
def Cut (X : ℝ) (x a b y e j : ℕ) : Prop :=
  ∃ i z f u g, Trace x i j z f ∧ Trace z u (b-j) y g ∧ a = i+u ∧ e = f+g ∧
    slope i j*X ≤ z ∧ (z:ℝ) ≤ slope i j*X+200

variable {X Y : ℝ} {x a b y e i j z f u v g k n : ℕ}

theorem Cut.before (q : Cut (slope i j*X) z u v y g k) (p : Trace x i j z f) :
    Cut X x (i+u) (j+v) y (f+g) (j+k) := by
  obtain ⟨a,w,e,m,h,r,t,rfl,rfl,hl,hh⟩ := q
  refine ⟨i+a,w,f+e,m,h,p.append r,?_,by omega,by omega,?_,?_⟩
  · rwa [Nat.add_sub_add_left]
  · rw [slope_add,mul_comm (slope i j),mul_assoc]
    exact hl
  rw [slope_add,mul_comm (slope i j),mul_assoc]
  exact hh

theorem shrink (p : Mark x i j z f) (hx : X ≤ x)
    (hs : slope i j ≤ 1/2) :
    slope i j*X ≤ z ∧
      (z:ℝ)-slope i j*X ≤ ((x:ℝ)-X)/2+i := by
  refine ⟨(mul_le_mul_of_nonneg_left hx (slope_pos i j).le).trans p.path.lower,?_⟩
  linarith only [p.upper,mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hx)]

theorem rest_gain (h : (n+1:ℝ)*(2*log 2) ≤ -log (slope (i+u) (j+v)))
    (hl : 1/2 < 2*slope i j) : (n:ℝ)*(2*log 2) ≤ -log (slope u v) := by
  have he := log_lt_log (by norm_num : (0:ℝ)<1/2) hl
  rw [log_div (by norm_num) (by norm_num),log_one,
    log_mul (by norm_num) (slope_pos i j).ne'] at he
  rw [slope_add,log_mul (slope_pos i j).ne' (slope_pos u v).ne'] at h
  linarith only [h,he]

theorem half_available (h : (n+1:ℝ)*(2*log 2) ≤ -log (slope a b)) :
    slope a b ≤ 1/2 := by
  apply (log_le_log_iff (slope_pos _ _) (by norm_num : (0:ℝ)<1/2)).mp
  rw [log_div (by norm_num) (by norm_num),log_one]
  have hh := log_pos (by norm_num : (1:ℝ)<2)
  linarith only [h,hh,mul_nonneg (Nat.cast_nonneg n) hh.le]

theorem positive_time (h : slope i j ≤ 1/2) : 0 < j := by
  by_contra! he
  have := slope_floor i j
  rw [Nat.eq_zero_of_le_zero he] at this h
  rw [pow_zero,mul_one] at this
  linarith only [h,this]

theorem crossings (p : Trace x a b y e) (hx : X ≤ x)
    (h : n*(2*log 2) ≤ -log (slope a b)) :
    ∃ S : Finset ℕ,
      (∀ j ∈ S, 0 < j ∧ j ≤ b ∧ Cut X x a b y e j) ∧
      200*(n:ℝ) ≤ 200*S.card + ((x:ℝ)-X) + 2*a := by
  induction n generalizing X x a b e with
  | zero =>
    exact ⟨∅,by simp,by simp; linarith only [hx,Nat.cast_nonneg (α:=ℝ) a]⟩
  | succ n ih =>
    rw [Nat.cast_succ] at h
    obtain ⟨i,j,z,f,u,v,g,q,r,rfl,rfl,rfl,hl,hs⟩ := p.first (by norm_num) (half_available h)
    have hj := positive_time hs
    obtain ⟨hy,hg⟩ := shrink q hx hs
    obtain ⟨S,hS,hc⟩ := ih r hy (rest_gain h hl)
    let T := S.image (j+·)
    have ht : T.card = S.card := card_image_of_injective _ (fun _ _ => Nat.add_left_cancel)
    have hm : ∀ k ∈ T, 0 < k ∧ k ≤ j+v ∧ Cut X x (i+u) (j+v) y (f+g) k := by
      intro k hk
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
      obtain ⟨_,hb,p⟩ := hS l hl
      exact ⟨by omega,by omega,p.before q.path⟩
    by_cases hgood : (z:ℝ) ≤ slope i j*X+200
    · have hj' : j ∉ T := by
        intro hj
        obtain ⟨k,hk,he⟩ := mem_image.mp hj
        have := (hS k hk).1
        omega
      refine ⟨insert j T,?_,?_⟩
      · intro k hk
        rcases mem_insert.mp hk with rfl|hk
        · exact ⟨hj,by omega,i,z,f,u,g,q.path,by simpa using r,rfl,rfl,hy,hgood⟩
        exact hm _ hk
      rw [card_insert_of_notMem hj',ht]
      push_cast
      linarith only [hg,hc,hy]
    refine ⟨T,hm,?_⟩
    rw [ht]
    push_cast
    linarith only [hg,hc,hgood]

end Bounds.Aggregate
