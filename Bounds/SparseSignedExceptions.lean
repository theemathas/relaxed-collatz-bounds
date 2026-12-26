import Bounds.SparseSignedLower

/-!
Count exceptions in the signed problem. Doubling the constant and
both endpoints forces every up step of every path to be an exception.
This transfers a lower bound for ups into one for exceptions.
-/

namespace Bounds.Signed

/-- Counts are ups, downs, exceptions, in that order. -/
inductive Marked (c : ℤ) : ℤ → ℕ → ℕ → ℕ → ℤ → Prop
  | nil {x} : 0 < x → Marked c x 0 0 0 x
  | up {x y a b e} : 0 < x → Marked c (3*x+c) a b e y →
      Marked c x (a+1) b (e + if 2 ∣ x then 1 else 0) y
  | down {x y a b e} : Marked c x a b e y → Marked c (2*x) a (b+1) e y

variable {c x y : ℤ} {a b e k : ℕ}

theorem Marked.count (p : Marked c x a b e y) : Counted c x a b y ∧ e ≤ a := by
  induction p with
  | nil h => exact ⟨.nil h,le_rfl⟩
  | up h _ ih => exact ⟨.up h ih.1,Nat.add_le_add ih.2 (by split <;> decide)⟩
  | down _ ih => exact ⟨.down ih.1,ih.2⟩

theorem Counted.mark (p : Counted c x a b y) : ∃ e, Marked c x a b e y := by
  induction p with
  | nil h => exact ⟨0,.nil h⟩
  | up h _ ih =>
    obtain ⟨e,p⟩ := ih
    exact ⟨_,.up h p⟩
  | down _ ih =>
    obtain ⟨e,p⟩ := ih
    exact ⟨e,.down p⟩

theorem Marked.even_end (p : Marked (2*c) x a b e y) :
    ∀ z, y = 2*z → e = a ∧ ∃ w, x = 2*w ∧ Counted c w a b z := by
  generalize hd : 2*c = d at p
  induction p with
  | nil h =>
    intro z hz
    exact ⟨rfl,z,hz,.nil (by omega)⟩
  | @up x y a b e h p ih =>
    intro z hz
    obtain ⟨he,w,hw,q⟩ := ih z hz
    have hx : 2 ∣ x := by omega
    rw [if_pos hx]
    refine ⟨by omega,x/2,by omega,.up (by omega) ?_⟩
    rw [show 3*(x/2)+c = w by omega]
    exact q
  | down _ ih =>
    intro z hz
    obtain ⟨he,w,hw,q⟩ := ih z hz
    exact ⟨he,2*w,by omega,.down q⟩

theorem marked_double :
    Marked (2*c) (2*x) a b e (2*y) ↔ e = a ∧ Counted c x a b y := by
  constructor
  · intro p
    obtain ⟨he,w,hw,q⟩ := p.even_end y rfl
    rw [show w = x by omega] at q
    exact ⟨he,q⟩
  · rintro ⟨rfl,q⟩
    obtain ⟨i,p⟩ := (q.scale 2 (by decide)).mark
    rw [(p.even_end y rfl).1] at p
    exact p

/-- On positive paths, an up step multiplies by at most 3+|c|. -/
theorem Counted.height (p : Counted c x a b y) :
    (2:ℤ)^b*y ≤ (3+(c.natAbs:ℤ))^a*x := by
  induction p with
  | nil => simp
  | @up x y a b h p ih =>
    apply ih.trans
    rw [pow_succ,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_mul]
    have ht : (c.natAbs:ℤ) ≤ c.natAbs*x :=
      le_mul_of_one_le_right (by positivity) (by omega)
    omega
  | @down x y a b p ih =>
    rw [pow_succ',mul_assoc,mul_left_comm _ (2:ℤ) x]
    exact mul_le_mul_of_nonneg_left ih (by decide)

private theorem down_limit {x : ℕ} (p : Counted (5^(k+1)) x a b 1) (hx : x < 5^(k+1)) :
    b < 3*(k+1)*(a+1) := by
  have h : 2^b ≤ (3+5^(k+1))^a*x := by
    have t := p.height
    rw [mul_one,Int.natAbs_pow,show (5:ℤ).natAbs = 5 by decide] at t
    exact_mod_cast t
  have hu : 3+5^(k+1) ≤ 2^(3*(k+1)) := by
    rw [pow_mul,pow_succ 5,pow_succ (2^3)]
    have h₁ := Nat.pow_le_pow_left (by decide : 5 ≤ 2^3) k
    have h₂ : 0 < 5^k := by positivity
    omega
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul (2:ℕ) (3*(k+1)) (a+1),pow_succ (2^(3*(k+1)))]
  apply h.trans_lt
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu a)).trans_lt
    (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))

/-- For each k there is a reachable pair (x,1) for 3x+5^(k+1)
requiring at least √(5^k/(3(k+1))) − 1 ups, no matter how many
halvings are allowed. -/
theorem hard_ups (k : ℕ) :
    ∃ x : ℕ, 0 < x ∧ x < 5^(k+1) ∧ Path (5^(k+1)) x 1 ∧
      ∀ a b, Counted (5^(k+1)) x a b 1 → 5^k ≤ 3*(k+1)*(a+1)^2 := by
  have ex : ∃ t : ℕ, 5^k ≤ 3*(k+1)*t^2 :=
    ⟨5^k,(Nat.le_self_pow (by decide : 2 ≠ 0) (5^k)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))⟩
  let T := Nat.find ex
  have ht : 5^k ≤ 3*(k+1)*T^2 := Nat.find_spec ex
  have hpos : 0 < T := by
    by_contra! hz
    rw [show T=0 by omega] at ht
    simp at ht
  have lo : (T-1)*(3*(k+1)*(T-1)) < 5^k := by
    rw [show (T-1)*(3*(k+1)*(T-1)) = 3*(k+1)*(T-1)^2 by ring]
    exact lt_of_not_ge (Nat.find_min ex (show T-1<T by omega))
  obtain ⟨x,hx,hu,p,q⟩ := hard_box _ _ _ lo
  refine ⟨x,hx,hu,p,?_⟩
  intro a b r
  have ha : T ≤ a+1 := by
    by_contra! h
    have hl : 3*(k+1)*(T-1) ≤ b := (q a b r).resolve_left (by omega)
    exact ((down_limit r hu).not_ge ((Nat.mul_le_mul_left _ (by omega)).trans hl))
  exact ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 2))

/-- Even constants force large exception counts on some reachable
pairs. For c = 2·5^(k+1), the endpoints are smaller than c and every
path needs at least √(c/(30(k+1))) − 1 exceptions. -/
theorem joint_exception_lower (k : ℕ) :
    let c := 2*(5:ℕ)^(k+1)
    ∃ x : ℕ, 0 < x ∧ x < c ∧ Path c x 2 ∧
      ∀ a b e, Marked c x a b e 2 → c ≤ 30*(k+1)*(e+1)^2 := by
  obtain ⟨x,hx,hu,p,q⟩ := hard_ups k
  obtain ⟨a,b,r⟩ := p.count
  dsimp only
  refine ⟨2*x,by omega,by omega,?_,?_⟩
  · push_cast
    simpa only [mul_one] using (r.scale 2 (by decide)).path
  intro i j e t
  push_cast at t
  obtain ⟨he,u⟩ := (marked_double (y:=1)).mp (by simpa only [mul_one] using t :
    Marked (2*(5^(k+1))) (2*x) i j e (2*1))
  rw [he,pow_succ (5:ℕ) k]
  nlinarith [q i j u]

end Bounds.Signed
