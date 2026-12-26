import Bounds.SparseSignedCost
import Bounds.SparseReverseSaving

/-!
The same sparse arithmetic lemma applies at either signed endpoint.
One compares bit lengths before invoking it at the actual path source.
-/

namespace Bounds.Signed.Blocks
open RelaxedCollatz Saving
open Bounds.Sparse (Expansion)

variable {c : ℤ} {rev : Bool} {x y u v a b J R s m D L : ℕ}

private theorem fit (h : L ≤ J+Nat.log 2 u)
    (p : Expansion J (2^J) (J*(L+1)) (ratio a b*v-u)) :
    SparseEq J (2^(2*J)) (Nat.log 2 u) u v a b := by
  apply (p.mono (Nat.pow_le_pow_right (by decide : 0<2) (by omega : J ≤ 2*J))
    le_rfl).sparseEq (by positivity)
  have hp : J*(J+1) ≤ 2^(2*J) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self
  apply le_trans _ (Nat.mul_le_mul_right (Nat.log 2 u+1) hp)
  rw [Nat.mul_assoc,Nat.mul_succ (J+1)]
  exact Nat.mul_le_mul_left J (by rw [Nat.succ_mul]; omega)

/-- Only need the estimate at a source within R*m bits of this endpoint. -/
theorem local_step (prog : Blocks c rev R) (hR : 0 < R)
    (hs : 0 < s) (hm : 0 < m) (hx : 0 < x)
    (est : ∀ {L u v a b : ℕ}, m ≤ L → L ≤ Nat.log 2 x → Nat.log 2 x ≤ R*m+L →
      R*m ≤ 2^(L/s) → 2^(2*(R*m)) ≤ 2^(L/s) → 2^L ≤ u → u ≤ 2^(L+1) →
      SparseEq (R*m) (2^(2*(R*m))) L u v a b → s*b ≤ D*(m+R*m+1)*L)
    (h : floorSize s m (3*R) ≤ Nat.log 2 x) :
    s*prog.price x ≤ 2*(Nat.log 2 x)^2 ∨
    ∃ y, 0 < y ∧ m + Nat.log 2 y ≤ Nat.log 2 x ∧
      s*prog.price x ≤ (4*D*(R+1)+1)*(m*Nat.log 2 x) + s*prog.price y := by
  by_cases good : Valid c rev x
  case neg =>
    left
    rw [price,dif_neg good]
    simp
  let L := Nat.log 2 x
  let J := R*m
  have hr : m ≤ J := Nat.le_mul_of_pos_left _ hR
  have hj : J ≤ R*(m+1) := Nat.mul_le_mul_left R (Nat.le_succ _)
  have h3 : s*(2*J) + s*J ≤ L := by
    rw [show s*(2*J)+s*J = s*(3*J) by ring]
    apply le_trans _ h
    unfold floorSize J
    rw [Nat.mul_assoc 3]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hj)
  have hsJ : s*J ≤ L := by omega
  have hJ := Nat.le_mul_of_pos_left J hs
  obtain ⟨y,hy,hg,he,a,b,p,_,lo,_,exp⟩ := prog m x good (hJ.trans hsJ)
  have hd : m + Nat.log 2 y ≤ L := log_drop hy.pos hg
  have enough : ∃ u v : ℕ, 0 < u ∧ Nat.log 2 u ≤ L ∧ L ≤ J+Nat.log 2 u ∧
      Expansion J (2^J) (J*(L+1)) (ratio a b*v-u) := by
    cases rev with
    | false => exact ⟨x,y,hx,le_rfl,by omega,exp⟩
    | true => exact ⟨y,x,hy.pos,by omega,Sparse.Reverse.log_control hx he,exp⟩
  obtain ⟨u,v,hu,hU,low,e⟩ := enough
  have room : 2*J ≤ Nat.log 2 u / s :=
    (Nat.le_div_iff_mul_le hs).mpr (by rw [Nat.mul_comm]; omega)
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) room
  have hmU : m ≤ Nat.log 2 u := by
    have h' := room.trans (Nat.div_le_self _ s)
    omega
  have hj' := (show J ≤ 2*J by omega).trans (Nat.lt_two_pow_self.le.trans hpow)
  have hb := est hmU hU low hj' hpow (Nat.pow_log_le_self _ hu.ne')
    (Nat.lt_pow_succ_log_self (by decide) u).le (fit low e)
  refine .inr ⟨y,hy.pos,hd,?_⟩
  apply (Nat.mul_le_mul_left s (prog.extend hy p)).trans
  rw [Nat.mul_add]
  apply Nat.add_le_add_right
  have h1 : 2*(s*b) ≤ 4*D*(R+1)*(m*L) := by
    apply (Nat.mul_le_mul_left 2 hb).trans
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact (count_bound hm hj).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left m hU))
  have h2 := Nat.mul_le_mul_left s (Sparse.Reverse.counts lo)
  rw [Nat.mul_add] at h2
  have h3' := hsJ.trans (Nat.le_mul_of_pos_left _ hm)
  rw [Nat.mul_add,Nat.succ_mul]
  simp only [L,J] at h1 h3' ⊢
  omega

theorem sample_step (prog : Blocks c rev R) (hR : 0 < R)
    (hs : 0 < s) (hm : 0 < m) (est : SampleEstimate s m D) (hx : 0 < x)
    (h : floorSize s m (3*R) ≤ Nat.log 2 x) :
    s*prog.price x ≤ 2*(Nat.log 2 x)^2 ∨
    ∃ y, 0 < y ∧ m + Nat.log 2 y ≤ Nat.log 2 x ∧
      s*prog.price x ≤ (4*D*(R+1)+1)*(m*Nat.log 2 x) + s*prog.price y := by
  apply prog.local_step hR hs hm hx _ h
  intro L u v a b hmL _ _ hJ hK hu hu' eq
  exact est hmL hJ hK hu hu' eq

theorem transfer {S U : ℕ} (prog : Blocks c rev R) (hR : 0 < R)
    (arith : ∀ s, S ≤ s → SampleEstimate s (2^(U*s^2)) D) :
    ∃ C : ℕ, ∀ x, 0 < x →
      Nat.log 2 (Nat.log 2 x) * (prog.price x)^2 ≤ C * (Nat.log 2 x)^4 := by
  apply optimize (S:=S+3*R) (U:=U+4) (A:=4*D*(R+1)+1+2+2*R) prog.price
    (by omega) prog.base
  intro s hs ps x hx hl
  have hm : 0 < 2^(U*s^2) := by positivity
  have step := fun (x : ℕ) (hx : 0 < x) =>
    prog.sample_step hR ps hm (arith s (by omega)) hx
  exact absorb (total prog.price _ hm prog.base step hx) ps
    (enough_room ps (by omega) hl)

theorem saving (prog : Blocks c rev R) (hR : 0 < R) :
    ∃ C : ℕ, ∀ L x : ℕ, Valid c rev x → Nat.log 2 x ≤ L →
      ∃ y a b, Valid c rev y ∧ y ≤ 2^R ∧ Route c rev x a b y ∧
        Nat.log 2 L * (a+b)^2 ≤ C*L^4 := by
  obtain ⟨C,h⟩ := prog.transfer hR ladder_estimate
  refine ⟨2*C+2*(2*R)^2,?_⟩
  intro L x hx hl
  obtain ⟨y,a,b,hy,he,p,hp⟩ := prog.attained hx
  exact ⟨y,a,b,hy,he,p,(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 2)).trans
    (saving_mono (prog.base x hx.pos) (h x hx.pos) hl)⟩

end Bounds.Signed.Blocks
