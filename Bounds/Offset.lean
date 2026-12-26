import Bounds.Window

/-! Bound every normalized offset by an absolute multiple of any
common ratio ceiling at that halving budget. -/

namespace Bounds.Offset
open RelaxedCollatz

theorem choose_constants (A P : ℕ) :
    ∃ D L : ℕ, 0 < D ∧ (30001:ℚ) ≤ L ∧ (A:ℚ)*charge D P L ≤ L := by
  let D := 16*A*P+1
  let L := 2*A*(4+D)+30001
  have hd : 0 < D := by omega
  have hD : (16:ℚ)*A*P ≤ D := by exact_mod_cast (show 16*A*P ≤ D by omega)
  have hL : (2:ℚ)*A*(4+D) ≤ L := by exact_mod_cast (show 2*A*(4+D) ≤ L by omega)
  refine ⟨D,L,hd,by exact_mod_cast (show 30001 ≤ L by omega),?_⟩
  have h : (A:ℚ)*(8*L*P/D) ≤ L/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α:=ℚ) L)]
  unfold charge
  rw [mul_add]
  linarith

/-- First level attaining half of M, or H if none occurred earlier. -/
theorem first_level (n H : ℕ) (M : ℚ) :
    ∃ c : ℕ, c ≤ H ∧ (c = H ∨ ∃ a y, Runs n a c y ∧ M/2 ≤ ratio a c) ∧
      ∀ a b y, Runs n a b y → b < c → ratio a b ≤ M/2 := by
  classical
  let E (b : ℕ) := b = H ∨ ∃ a y, Runs n a b y ∧ M/2 ≤ ratio a b
  have h : ∃ b, E b := ⟨H,.inl rfl⟩
  refine ⟨Nat.find h,Nat.find_min' h (.inl rfl),Nat.find_spec h,?_⟩
  intro a b y p hb
  by_contra! hu
  exact Nat.find_min h hb (.inr ⟨a,y,p,hu.le⟩)

def Doubling (A : ℕ) := ∀ (x : ℕ) (W : ℕ → ℚ) (C : ℚ),
    0 < x → Cost.Global x W C →
    ∃ i j z, Runs x i j z ∧ 2 < ratio i j ∧ W j ≤ W 0 + A*C

/-- Apply doubling at the comparison endpoint. The extra halving count
must exhaust the budget, so its charge bounds the entire remaining sum. -/
theorem total_bound {A P n H c a x D : ℕ} {M L : ℚ}
    (hdouble : Doubling A) (hcost : SquareCost P)
    (hD : 0 < D) (hL : 30001 ≤ L) (hbudget : A*charge D P L ≤ L)
    (hn : 0 < n) (hc : Ceiling n H M)
    (p : Runs n a c x) (hc' : c ≤ H) (hr : M/2 ≤ ratio a c)
    (hV : V a c x ≤ (n:ℚ)+(4*L+1)*M) :
    total (weight n H M L) H ≤ total (weight n H M L) c + L := by
  have hg := global_charge hn hc hcost hD hL p hc' hr hV
  have hx := Within.pos (x:=n) (y:=x) (n:=a+c) ⟨_,_,p,le_rfl⟩ hn
  obtain ⟨i,j,z,r,hgain,hw⟩ := hdouble _ _ _ hx hg
  have hj : H ≤ c+j := by
    by_contra! h
    have hu := hc _ _ _ (p.append r) h.le
    rw [ratio_append] at hu
    linarith [mul_lt_mul_of_pos_left hgain (ratio_pos a c)]
  let w := weight n H M L
  change total w (c+j) ≤ total w (c+0) + A*charge D P L at hw
  rw [Nat.add_zero] at hw
  have hm := total_mono (w:=w) (fun i => (weight_bounds hc i).1) hj
  exact hm.trans (hw.trans (add_le_add_right hbudget _))

theorem bound_aux {A P n D : ℕ} {L : ℚ} (hdouble : Doubling A) (hcost : SquareCost P)
    (hD : 0 < D) (hL : 30001 ≤ L) (hbudget : A*charge D P L ≤ L)
    (hn : 0 < n) (H : ℕ) {M : ℚ} (hc : Ceiling n H M) :
    ∀ a b y, Runs n a b y → b ≤ H → V a b y ≤ (n:ℚ)+8*L*M := by
  induction H using Nat.strong_induction_on generalizing M with
  | h H ih =>
    obtain ⟨c,hc',cut,early⟩ := first_level n H M
    have hm := hc.pos
    have hlo := mul_le_mul_of_nonneg_right hL hm.le
    have before : ∀ i j z, Runs n i j z → j < c → V i j z ≤ (n:ℚ)+4*L*M := by
      intro i j z r hj
      have hh : Ceiling n j (M/2) := fun u v w p h => early u v w p (by omega)
      have hb := ih j (by omega) hh i j z r le_rfl
      linarith
    have base : ∀ i j z, Runs n i j z → j ≤ c → V i j z ≤ (n:ℚ)+(4*L+1)*M := by
      intro i j z r hj
      by_cases h : j = 0
      · subst j
        rw [no_down r]
        linarith [hc.one]
      obtain ⟨u,v,s,he⟩ := last_down r (by omega)
      have hpre := before _ _ _ s (by omega)
      have hratio := hc _ _ _ s (by omega)
      linarith
    intro a b y p hb
    by_cases h : b ≤ c
    · linarith [base _ _ _ p h]
    have hbase := fun i z r => base i c z r le_rfl
    rcases cut with he|⟨i,x,s,hr⟩
    · omega
    have hsum := total_bound hdouble hcost hD hL hbudget hn hc s hc' hr (hbase _ _ s)
    exact cap_from_weight hc (by linarith) hbase hsum p hb (by omega)

end Bounds.Offset

namespace Bounds
open RelaxedCollatz

/-- Every path with at most H halvings satisfies the bound. The
hypothesis on M says that it majorizes the ratio of every such path,
with no restriction on the number of upward steps. -/
theorem offset_bound :
    ∃ K : ℕ, ∀ (n H : ℕ) (M : ℚ), 0 < n →
      (∀ a b y, Runs n a b y → b ≤ H → ratio a b ≤ M) →
      ∀ a b y, Runs n a b y → b ≤ H → ratio a b*y - n ≤ K*M := by
  obtain ⟨A,_,hA⟩ := Cost.double
  obtain ⟨P,hP⟩ := Offset.square_cost
  obtain ⟨D,L,hD,hL,hB⟩ := Offset.choose_constants A P
  refine ⟨8*L,?_⟩
  intro n H M hn hc a b y p hb
  have h := Offset.bound_aux hA hP hD hL hB hn H hc a b y p hb
  unfold Offset.V at h
  push_cast
  linarith [ratio_pos a b]

end Bounds
