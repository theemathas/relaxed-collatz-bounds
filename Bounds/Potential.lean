import Bounds.Double

/-! Universal potential bounds for a fixed budget of halvings.
V = R(y+1/2) is unchanged at U and increases by R/2 at D. -/

namespace Bounds.Offset
open RelaxedCollatz

def V (a b y : ℕ) := ratio a b * (y+1/2)

def Ceiling (n H : ℕ) (M : ℚ) : Prop :=
  ∀ a b y : ℕ, Runs n a b y → b ≤ H → ratio a b ≤ M

theorem Ceiling.one {n H : ℕ} {M : ℚ} (hc : Ceiling n H M) : 1 ≤ M := by
  have h := hc 0 0 n (.nil _) (Nat.zero_le H)
  simpa [ratio] using h

theorem Ceiling.pos {n H : ℕ} {M : ℚ} (hc : Ceiling n H M) : 0 < M :=
  lt_of_lt_of_le (by norm_num) hc.one

theorem ratio_up (a b : ℕ) : ratio (a+1) b = ratio a b / 3 := by
  rw [ratio,ratio,pow_succ]
  field_simp

theorem ratio_down (a b : ℕ) : ratio a (b+1) = 2 * ratio a b := by
  rw [ratio,ratio,pow_succ']
  ring

theorem no_down {n a y : ℕ} (p : Runs n a 0 y) : V a 0 y = n+1/2 := by
  induction a generalizing n with
  | zero =>
    cases p
    simp [V,ratio]
  | succ a ih =>
    cases p with
    | up p =>
      have h := ih p
      unfold V at *
      rw [ratio_up]
      push_cast at h
      linarith

theorem last_down {n a b y : ℕ} (p : Runs n a b y) (hb : 0 < b) :
    ∃ i z, Runs n i (b-1) (2*z) ∧ V a b y = V i (b-1) (2*z) + ratio i (b-1)/2 := by
  induction p with
  | nil => omega
  | @up x y a b p ih =>
    obtain ⟨i,z,h,e⟩ := ih hb
    refine ⟨i+1,z,.up h,?_⟩
    unfold V at *
    rw [ratio_up,ratio_up i]
    linarith
  | @down x y a b p ih =>
    by_cases h : b = 0
    · subst b
      refine ⟨0,x,.nil _,?_⟩
      have e := no_down p
      unfold V at *
      rw [ratio_down]
      norm_num [show ratio 0 0 = 1 by norm_num [ratio]]
      linarith
    · obtain ⟨i,z,hp,e⟩ := ih (by omega)
      have hd := Runs.down hp
      rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at hd
      refine ⟨i,z,hd,?_⟩
      have he : ratio i b = 2*ratio i (b-1) := by
        simpa only [Nat.sub_add_cancel (by omega : 1 ≤ b)] using ratio_down i (b-1)
      unfold V at *
      rw [ratio_down,Nat.succ_sub_one,he]
      linarith

/-- A prefix whose potential is in the critical interval. -/
def Active (n H : ℕ) (M L : ℚ) (b a : ℕ) : Prop :=
  b < H ∧ ∃ y, Runs n a b y ∧ (n:ℚ)+6*L*M ≤ V a b y ∧ V a b y ≤ (n:ℚ)+8*L*M

open scoped Classical

/-- The largest normalized ratio at this level among active prefixes.
For a fixed number of halvings the smallest up count gives the maximum. -/
noncomputable def weight (n H : ℕ) (M L : ℚ) (b : ℕ) :=
  if h : ∃ a, Active n H M L b a then ratio (Nat.find h) b / M else 0

theorem weight_rep {n H b : ℕ} {M L : ℚ} :
    weight n H M L b = 0 ∨
    ∃ a, Active n H M L b a ∧ weight n H M L b = ratio a b/M := by
  unfold weight
  split
  next h => exact .inr ⟨_,Nat.find_spec h,rfl⟩
  · exact .inl rfl

theorem weight_after {n H b : ℕ} {M L : ℚ} (h : H ≤ b) :
    weight n H M L b = 0 := by
  rcases (weight_rep (n:=n) (H:=H) (b:=b) (M:=M) (L:=L)) with e|⟨a,ha,_⟩
  · exact e
  · exact absurd ha.1 h.not_gt

theorem weight_bounds {n H : ℕ} {M L : ℚ} (hc : Ceiling n H M) (b : ℕ) :
    0 ≤ weight n H M L b ∧ weight n H M L b ≤ 1 := by
  rcases (weight_rep (n:=n) (H:=H) (M:=M) (L:=L) (b:=b)) with e|⟨a,⟨hb,y,p,_⟩,e⟩
  · rw [e]; norm_num
  · rw [e]
    exact ⟨(div_pos (ratio_pos a b) hc.pos).le,(div_le_iff₀ hc.pos).mpr
      (by simpa using hc a b y p hb.le)⟩

theorem weight_majorizes {n H a b : ℕ} {M L : ℚ} (hc : Ceiling n H M)
    (ha : Active n H M L b a) : ratio a b ≤ weight n H M L b * M := by
  let h : ∃ i, Active n H M L b i := ⟨a,ha⟩
  rw [weight,dif_pos h,div_mul_cancel₀ _ hc.pos.ne']
  unfold ratio
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.find_min' h ha))

def total (w : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | k+1 => total w k + w k

theorem total_mono {w : ℕ → ℚ} (h : ∀ i, 0 ≤ w i) : Monotone (total w) := by
  exact monotone_nat_of_le_succ (fun i => by rw [total]; linarith [h i])

theorem total_add {w : ℕ → ℚ} (h : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (a b : ℕ) :
    total w (a+b) ≤ total w a + b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc,total]
    push_cast
    linarith [(h (a+b)).2]

theorem total_flat {w : ℕ → ℚ} {a b : ℕ} (h : ∀ i, a ≤ i → w i = 0)
    (hab : a ≤ b) : total w b = total w a := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih => rw [total,h _ hb,add_zero,ih]

/-- If the total weight from level b₀ onward is at most L, the
potential cannot cross its upper barrier. -/
theorem cap_from_weight {n H b₀ : ℕ} {M L : ℚ} (hc : Ceiling n H M) (hl : 1 ≤ L)
    (base : ∀ i z, Runs n i b₀ z → V i b₀ z ≤ (n:ℚ)+(4*L+1)*M)
    (sum : total (weight n H M L) H ≤ total (weight n H M L) b₀ + L)
    {a b y : ℕ} (p : Runs n a b y) (hb : b ≤ H) (h₀ : b₀ ≤ b) :
    V a b y ≤ (n:ℚ) + 8*L*M := by
  let w := weight n H M L
  have hm := hc.pos
  have hL := mul_le_mul_of_nonneg_right hl hm.le
  have hw : Monotone (total w) := total_mono (fun i => (weight_bounds hc i).1)
  have right (j : ℕ) (hj : j ≤ H) :
      (n:ℚ)+(6*L+1)*M+(total w j-total w b₀)*M ≤ n+8*L*M := by
    have h := mul_le_mul_of_nonneg_right ((hw hj).trans sum) hm.le
    change total w j * M ≤ (total w b₀+L)*M at h
    linarith
  apply le_trans _ (right b hb)
  induction b,h₀ using Nat.le_induction generalizing a y with
  | base =>
    have h := base a y p
    rw [sub_self,zero_mul,add_zero]
    linarith
  | succ b hb₀ ih =>
    obtain ⟨i,z,r,he⟩ := last_down p (by omega)
    rw [Nat.succ_sub_one] at r he
    have ht := ih r (by omega)
    have hr := hc i b _ r (by omega)
    rw [he]
    by_cases hd : V i b (2*z) < (n:ℚ)+6*L*M
    · have hw' := mul_le_mul_of_nonneg_right (hw (show b₀ ≤ b+1 by omega)) hm.le
      linarith
    · have ha : Active n H M L b i :=
        ⟨by omega,_,r,le_of_not_gt hd,ht.trans (right b (by omega))⟩
      have h := weight_majorizes hc ha
      change ratio i b ≤ w b * M at h
      rw [total]
      linarith [ratio_pos i b]

end Bounds.Offset
