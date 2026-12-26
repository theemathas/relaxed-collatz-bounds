import Mathlib.Data.Nat.Dist
import Bounds.EntropyGridSample

/-! Off-grid marks forced in every sufficiently long subinterval of
a sparse expansion. The offsets can be arbitrary separated columns
and the forbidden gaps can come from any monotone row sequence. -/

namespace Bounds.Entropy.Grid

variable {J x B R X w n d H v L : ℕ} {α : Fin (d+1) → ℕ} {b : ℕ → ℕ}

/-- A local obstruction to covering all differences of marks and
column offsets by the w-neighborhood of d+2 row positions. -/
theorem array_mark (E : Display x B R J)
    (hx : 2^X ≤ x) (hx' : x ≤ 2^(X+1))
    (hα : ∀ i j, i < j → α i+v ≤ α j)
    (hu : ∀ i, α i ≤ X+H)
    (hb : Monotone b) (hb₀ : b 0 = 0) (hb' : X+H < b (d+1))
    (hB : ∀ i, n+α i+b (d+1) ≤ B)
    (hd : d+1 ≤ 2^R) (hsize : (d+1)*(6*R+3*w+12) ≤ H)
    (hX : 5*R+3*w+7 < X) (hk : X ≤ H*2^L)
    (hv : 10^12*(2*H)*(L+1)^2 ≤ v) :
    ∃ i, ∃ j ≤ d, ∃ u, n+α i+b j+w < E.j u ∧ E.j u+w < n+α i+b (j+1) := by
  by_contra! h
  let T := factor n R w * (E.D*x)
  have hall (i) (j : ℕ) : ∃ z : ℤ, j ≤ d →
      |(2:ℚ)^width b j*z - T*scale (α i)*scale (b j)| ≤ 2^(5*R+3*w+7) := by
    by_cases hj : j ≤ d
    · have hu' : n+α i+b (j+1) ≤ B :=
        (Nat.add_le_add_left (hb (Nat.add_le_add_right hj 1)) _).trans (hB i)
      obtain ⟨z,hz⟩ := sample (w:=w) E (hb (Nat.le_succ j)) hu'
        (fun u => or_iff_not_imp_left.mpr (fun hh => h i j hj u (not_le.mp hh)))
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun hh => (hj hh).elim⟩
  choose Y hY using hall
  obtain ⟨ht,ht'⟩ := amplitude E hx hx' n w
  apply no_array ht ht' hY hα hu hb hb₀ hb' hd _ hX hk hv
  rw [show 5*R+3*w+7+R+5 = 6*R+3*w+12 by omega]
  exact hsize

private lemma uniform_hit (E : Display x B R J)
    (hx : 2^X ≤ x) (hx' : x ≤ 2^(X+1))
    (hB : n+v*(2*d+1) ≤ B) (hlo : v*d ≤ X+H) (hhi : X+H < v*(d+1))
    (hd : d+1 ≤ 2^R) (hsize : (d+1)*(6*R+3*w+12) ≤ H)
    (hX : 5*R+3*w+7 < X) (hk : X ≤ H*2^L)
    (hv : 10^12*(2*H)*(L+1)^2 ≤ v) :
    ∃ u, n < E.j u ∧ E.j u < n+v*(2*d+1) ∧
      ∀ k : ℕ, w < Nat.dist (E.j u) (n+v*k) := by
  let α (i : Fin (d+1)) := v*i.val
  let b (j : ℕ) := v*j
  have hα (i j : Fin (d+1)) (h : i < j) : α i+v ≤ α j := by
    unfold α
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ h
  have hu (i : Fin (d+1)) : α i ≤ X+H :=
    (Nat.mul_le_mul_left v (show i.val ≤ d by omega)).trans hlo
  have hb : Monotone b := fun _ _ h => Nat.mul_le_mul_left v h
  have hslot (i : Fin (d+1)) : n+α i+b (d+1) ≤ n+v*(2*d+1) := by
    unfold α b
    rw [add_assoc,← mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  obtain ⟨i,j,hj,u,hl,hr⟩ := array_mark E hx hx' hα hu hb (by simp [b]) hhi
    (fun i => (hslot i).trans hB) hd hsize hX hk hv
  have hi := hb (Nat.add_le_add_right hj 1)
  have := hslot i
  refine ⟨u,by omega,by omega,fun k => ?_⟩
  unfold α b at hl hr
  rcases le_or_gt k (i.val+j) with hk'|hk'
  · have hs := Nat.mul_le_mul_left v hk'
    rw [mul_add] at hs
    unfold Nat.dist
    omega
  · have hs := Nat.mul_le_mul_left v hk'
    rw [Nat.mul_succ,mul_add] at hs
    rw [Nat.mul_succ] at hr
    unfold Nat.dist
    omega

/-- In every translated window of length 5X, some exponent exceeds
distance w from every grid point. The ratio 3^t / 2^v incurs no
accumulated drift cost. -/
theorem sparse_mark (E : Display x B R J)
    (hx : 2^X ≤ x) (hx' : x ≤ 2^(X+1)) (hB : n+5*X ≤ B)
    (hv₀ : 0 < v) (hvX : v ≤ X) (hd : X/v+2 ≤ 2^R)
    (hsize : (X/v+2)*(6*R+3*w+12) ≤ H)
    (hk : X ≤ H*2^L) (hv : 10^12*(2*H)*(L+1)^2 ≤ v) :
    ∃ u, n < E.j u ∧ E.j u < n+5*X ∧
      ∀ k : ℕ, w < Nat.dist (E.j u) (n+v*k) := by
  have hl : 6*R+3*w+12 ≤ H :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0<X/v+2)).trans hsize
  have hsmall : H < v := by
    have h := Nat.le_mul_of_pos_right (10^12*(2*H)) (by positivity : 0<(L+1)^2)
    omega
  let d := (X+H)/v
  have hlo : v*d ≤ X+H := Nat.mul_div_le _ _
  have hhi : X+H < v*(d+1) := Nat.lt_mul_div_succ _ hv₀
  have hd' : d+1 ≤ X/v+2 := by
    have ht := Nat.lt_mul_div_succ X hv₀
    have hs : v*d < v*(X/v+1+1) := by rw [Nat.mul_succ]; omega
    have hh := Nat.lt_of_mul_lt_mul_left hs
    omega
  have hspan : v*(2*d+1) ≤ 5*X := by
    rw [Nat.mul_succ,mul_left_comm]
    omega
  obtain ⟨u,h₀,h₁,h₂⟩ := uniform_hit E hx hx'
    ((Nat.add_le_add_left hspan n).trans hB) hlo hhi (hd'.trans hd)
    ((Nat.mul_le_mul_right _ hd').trans hsize) (by omega) hk hv
  exact ⟨u,h₀,h₁.trans_le (Nat.add_le_add_left hspan n),h₂⟩

/-- Set both positions to zero in a slot with coefficient zero. -/
private def trimmed (E : Display x B R J) : Display x B R J where
  D := E.D
  y := E.y
  a := E.a
  c := E.c
  j := fun u => if E.c u = 0 then 0 else E.j u
  i := fun u => if E.c u = 0 then 0 else E.i u
  count := E.count
  pos := E.pos
  size := E.size
  digits := E.digits
  low := by
    intro u
    split
    · simpa [RelaxedCollatz.ratio] using
        one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n:=R)
    · exact E.low u
  high := by
    intro u
    split
    · simpa [RelaxedCollatz.ratio] using
        one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n:=R)
    · exact E.high u
  eqn := by
    refine Eq.trans (congrArg ((E.D:ℚ)*x + ·) (Finset.sum_congr rfl ?_)) E.eqn
    intro i _
    by_cases h : E.c i = 0 <;> simp [h]

/-- The off-grid mark can be required to have nonzero coefficient. -/
theorem sparse_support (E : Display x B R J)
    (hx : 2^X ≤ x) (hx' : x ≤ 2^(X+1)) (hB : n+5*X ≤ B)
    (hv₀ : 0 < v) (hvX : v ≤ X) (hd : X/v+2 ≤ 2^R)
    (hsize : (X/v+2)*(6*R+3*w+12) ≤ H)
    (hk : X ≤ H*2^L) (hv : 10^12*(2*H)*(L+1)^2 ≤ v) :
    ∃ u, E.c u ≠ 0 ∧ n < E.j u ∧ E.j u < n+5*X ∧
      ∀ k : ℕ, w < Nat.dist (E.j u) (n+v*k) := by
  obtain ⟨u,hu⟩ := sparse_mark (trimmed E) hx hx' hB hv₀ hvX hd hsize hk hv
  by_cases hz : E.c u = 0
  · simp [trimmed,hz] at hu
  · exact ⟨u,hz,by simpa only [trimmed,if_neg hz] using hu⟩

end Bounds.Entropy.Grid
