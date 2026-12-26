import Bounds.Growth

/-! The decreasing lower-bound recurrence of Section 8. We compare
integer endpoints at each checkpoint using a power-of-three multiplier.
No finite certificates or large-input estimates are needed. -/

namespace Bounds
open RelaxedCollatz

/-- Cut a legal word after a prescribed number of its halvings. -/
theorem split_down {x a b y k : ℕ} (p : Runs x a b y) (hk : k ≤ b) :
    ∃ i j z, Runs x i k z ∧ Runs z j (b-k) y ∧ a=i+j := by
  induction p generalizing k with
  | nil x =>
    have : k = 0 := by omega
    subst k
    exact ⟨0,0,x,.nil x,.nil x,rfl⟩
  | @up x y a b _ ih =>
    obtain ⟨i,j,z,h,h',he⟩ := ih hk
    exact ⟨i+1,j,z,.up h,h',by omega⟩
  | @down x y a b p ih =>
    cases k with
    | zero => exact ⟨0,a,2*x,.nil _,.down p,by omega⟩
    | succ k =>
      obtain ⟨i,j,z,h,h',he⟩ := ih (by omega : k ≤ b)
      exact ⟨i,j,z,.down h,by rwa [Nat.succ_sub_succ_eq_sub],he⟩

/-- A comparison integer stays strictly above the route. -/
theorem compare_upper {x a b y t : ℕ} (p : Runs x a b y)
    (hx : x < 2^b*t) : y < 3^a*t := by
  induction p generalizing t with
  | nil => simpa using hx
  | @up x y a b _ ih =>
    rw [pow_succ,Nat.mul_assoc]
    apply ih
    rw [Nat.mul_left_comm]
    omega
  | @down x y a b _ ih =>
    apply ih
    rw [pow_succ',Nat.mul_assoc] at hx
    omega

/-- A path starting in the upper half of a comparison interval
requires strictly more than its prescribed number of halvings. -/
theorem barrier {x a b k t : ℕ} (p : Runs x a b 1) (hx : 0 < x)
    (hlo : x < 2^k*t) (hhi : 2^k*t < 2*x) : k < b := by
  by_contra! hb
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [pow_add,Nat.mul_assoc] at hlo hhi
  have h := compare_upper p hlo
  have h₁ := Nat.mul_le_mul_left (2^b) (show 2 ≤ 3^a*(2^r*t) from h)
  have h₂ := Nat.mul_lt_mul_of_pos_left hhi (by positivity : 0 < 3^a)
  have h₃ := (product_bounds p hx).1
  rw [Nat.mul_left_comm (3^a),Nat.mul_left_comm (3^a) 2] at h₂
  omega

namespace Auxiliary

/-- v₂(X+1), found by bounded search. -/
def k (X : ℕ) :=
  Nat.findGreatest (fun e => 2^e ∣ X+1) (Nat.log 2 (X+1))

def p (X : ℕ) := Nat.log 3 (2^(k X-1))

def oddPart (X : ℕ) := (X+1)/2^(k X)

def next (X : ℕ) := 3^(p X) * oddPart X

theorem div_k (X : ℕ) : 2^(k X) ∣ X+1 :=
  Nat.findGreatest_spec (P:=fun e => 2^e ∣ X+1) (Nat.zero_le (Nat.log 2 (X+1))) (show 2^0 ∣ X+1 by simp)

theorem exact_power (X : ℕ) : 2^(k X)*oddPart X = X+1 := Nat.mul_div_cancel' (div_k X)

theorem maximal (X : ℕ) {e : ℕ} (h : 2^e ∣ X+1) : e ≤ k X := by
  have he := Nat.le_log_of_pow_le (by decide : 1<2) (Nat.le_of_dvd (by omega) h)
  by_contra! hh
  exact Nat.findGreatest_is_greatest hh he h

theorem odd (X : ℕ) : oddPart X % 2 = 1 := by
  by_contra! he
  have hd : 2^(k X+1) ∣ X+1 := by
    rw [pow_succ,← exact_power X]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero (by omega))
  have := maximal X hd
  omega

theorem next_odd (X : ℕ) : next X % 2 = 1 := by
  rw [next,Nat.mul_mod,three_pow_odd,odd]

theorem gain {X : ℕ} (h : X%2 = 1) : 2*3^(p X) ≤ 2^(k X) := by
  have hk : 1 ≤ k X := maximal X (Nat.dvd_of_mod_eq_zero (by omega))
  have ht : 3^(p X) ≤ 2^(k X-1) :=
    Nat.pow_log_le_self 3 (by positivity : 2^(k X-1) ≠ 0)
  apply le_trans (Nat.mul_le_mul_left 2 ht)
  rw [← pow_succ',Nat.sub_add_cancel hk]

theorem decrease {X : ℕ} (hx : 1 < X) (h : X%2 = 1) : next X < X := by
  have ht := Nat.mul_le_mul_right (oddPart X) (gain h)
  rw [Nat.mul_assoc,exact_power] at ht
  unfold next
  omega

def forced (X : ℕ) : ℕ :=
  if _h : 1 < X ∧ X%2=1 then k X + forced (next X) else 0
termination_by X
decreasing_by exact decrease _h.1 _h.2

/-- At a checkpoint the actual value x lies in
3^u (X-1) < x ≤ 3^u X. This leaves the same type of comparison
available at the next checkpoint, with an updated multiplier. -/
theorem advance {X x a b u : ℕ} (hX : 1 < X) (ho : X%2 = 1)
    (route : Runs x a b 1)
    (lo : 3^u*X < x+3^u) (hi : x ≤ 3^u*X) :
    k X < b ∧ ∃ v z A, Runs z A (b-k X) 1 ∧
      3^v*next X < z+3^v ∧ z ≤ 3^v*next X := by
  have h3 := Nat.mul_le_mul_left (3^u) (show 3 ≤ X by omega)
  have hp : 0 < 3^u := by positivity
  have heq : 2^(k X)*(3^u*oddPart X) = 3^u*X + 3^u := by
    rw [Nat.mul_left_comm,exact_power,Nat.mul_add,Nat.mul_one]
  have h₁ : x < 2^(k X)*(3^u*oddPart X) := by omega
  have h₂ : 2^(k X)*(3^u*oddPart X) < 2*x := by omega
  have hx : 0 < x := by omega
  have hb := barrier route hx h₁ h₂
  obtain ⟨i,A,z,prefixP,suffixP,_⟩ := split_down route hb.le
  have hu : z < 3^(i+u)*oddPart X := by
    rw [pow_add,Nat.mul_assoc]
    exact compare_upper prefixP h₁
  have hl : 2^(k X)*(3^(i+u)*oddPart X) < 2^(k X)*z + 2*3^(i+u) := by
    have ht := Nat.mul_lt_mul_of_pos_left lo (by positivity : 0 < 3^i)
    have hs := (product_bounds prefixP hx).1
    rw [Nat.mul_add] at ht
    rw [pow_add,Nat.mul_left_comm,Nat.mul_assoc,exact_power,Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_add]
    omega
  have hg := Nat.mul_le_mul_left (2^(k X)) hu
  rw [Nat.mul_succ] at hg
  have hk : p X ≤ i+u := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp
    have := gain ho
    omega
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hk
  have he : 3^(i+u)*oddPart X = 3^v*next X := by
    rw [hv,pow_add,next,Nat.mul_left_comm]
    ring
  rw [he] at hu hl
  refine ⟨hb,v,z,A,suffixP,?_,hu.le⟩
  have hs := Nat.mul_le_mul_right (3^v) (gain ho)
  rw [Nat.mul_assoc,← pow_add,← hv] at hs
  apply (Nat.mul_lt_mul_left (by positivity : 0 < 2^(k X))).mp
  rw [Nat.mul_add]
  omega

theorem forced_lt_aux {X x a b u : ℕ} (hX : 1 < X) (ho : X%2 = 1)
    (route : Runs x a b 1)
    (lo : 3^u*X < x+3^u) (hi : x ≤ 3^u*X) : forced X < b := by
  induction X using Nat.strong_induction_on generalizing x a b u with
  | h X ih =>
    obtain ⟨hb,v,z,A,p,hlo,hhi⟩ := advance hX ho route lo hi
    rw [forced,dif_pos ⟨hX,ho⟩]
    by_cases he : 1 < next X
    · have h := ih (next X) (decrease hX ho) he (next_odd X) p hlo hhi
      omega
    · have h : forced (next X) = 0 := by
        rw [forced,dif_neg (fun h => he h.1)]
      omega

/-- Every relaxed solution from an odd X>1 has *more* halvings than
the sum along the auxiliary decreasing recurrence. -/
theorem forced_lt {X a b : ℕ} (hX : 1 < X) (ho : X%2 = 1)
    (route : Runs X a b 1) : forced X < b :=
  forced_lt_aux (u:=0) hX ho route (by simp) (by simp)

end Auxiliary
end Bounds
