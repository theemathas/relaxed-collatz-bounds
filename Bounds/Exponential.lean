import Bounds.Growth
import Bounds.Length

/-! An elementary equivalence with an extremal growth condition.
It does not use the finite checks for the quadratic theorem. -/

namespace Bounds
open RelaxedCollatz

/-- Large growth forces a short prefix ending at an integer at most q. -/
theorem compact {x q : ℕ} (hx : 0 < x) (hg : 2 * 3^q * x ≤ G x q) :
    ∃ z, Within x z (3*q + Nat.log 2 x) ∧ z ≤ q := by
  obtain ⟨b,y,p,he⟩ := G_attained hx q
  obtain ⟨i,j,z,r,hi,hj,hr,h1,h2⟩ := peak p
  have hy := Within.pos (x:=x) (y:=y) (n:=q+b) ⟨_,_,p,le_rfl⟩ hx
  have hp : 2^b ≤ 4^q*x :=
    (Nat.le_mul_of_pos_right _ hy).trans (product_bounds p hx).2
  have hb : b ≤ 2*q + Nat.log 2 x := by
    have ht := Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide : 1<2) x)
      (by positivity : 0 < 4^q)
    have heq : 4^q*2^(Nat.log 2 x).succ = 2^(2*q+(Nat.log 2 x).succ) := by
      rw [pow_add,pow_mul]
      rfl
    rw [heq] at ht
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (hp.trans_lt ht)
    omega
  refine ⟨z,⟨i,j,r,by omega⟩,?_⟩
  rw [he] at hg
  have hy' : (2:ℚ)*x ≤ ratio q b*y := by
    have h : (2:ℚ)*3^q*x ≤ 2^b*y := by exact_mod_cast hg
    rw [ratio,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  have hi' : (i:ℚ) ≤ q := by exact_mod_cast hi
  have hq : (0:ℚ) ≤ q := by positivity
  have hz : (z:ℚ) ≤ q := by
    apply le_of_mul_le_mul_left _ (ratio_pos i j)
    linarith [mul_le_mul_of_nonneg_right hi' (ratio_pos i j).le,
      mul_nonneg hq (ratio_pos i j).le]
  exact_mod_cast hz

theorem log_four {u : ℕ} (hu : 16 ≤ u) : u^4 ≤ 2^u := by
  induction u,hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    have h1 : 6*(u+1) ≤ 7*u := by omega
    have h2 := Nat.pow_le_pow_left h1 4
    rw [mul_pow,mul_pow] at h2
    rw [pow_succ 2]
    omega

theorem pad_one (k : ℕ) : Runs 1 k (2*k) 1 := by
  induction k with
  | zero => exact .nil 1
  | succ k ih =>
    have triplet : Runs 1 1 2 1 := .up (.down (.down (.nil 1)))
    rw [Nat.mul_succ]
    exact ih.append triplet

theorem extra_gain {r s : ℕ} (h : 3*r ≤ s) : 3^s*2^r ≤ 2^(2*s) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
  calc
    _ = (3^3*2)^r * 3^v := by rw [pow_add,pow_mul,mul_pow]; ring
    _ ≤ (2^6)^r * (2^2)^v :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) r) (Nat.pow_le_pow_left (by decide) v)
    _ = _ := by rw [← pow_mul,← pow_mul,← pow_add]; congr 1; omega

/-- Uniform logarithmic cost, using the floor of the binary logarithm. -/
def Uniform : Prop :=
  ∃ C : ℕ, ∀ x : ℕ, 2 ≤ x → tau x ≤ C * Nat.log 2 x

/-- Equivalent to liminf m(q)^(1/q) > 3. A fixed k works for every q
above the threshold. -/
def Exponential : Prop :=
  ∃ k q₀ : ℕ, 0 < k ∧ ∀ q : ℕ, q₀ ≤ q → 3^q * 2^(q/k) ≤ m q

theorem growth_of_uniform (h : Uniform) : Exponential := by
  obtain ⟨C,hC⟩ := h
  let k := C+3
  refine ⟨k,0,by omega,?_⟩
  intro q _
  obtain ⟨x,hx,he⟩ := m_attained q
  rw [← he]
  by_cases hx' : 2^(q/k) ≤ x
  · exact (Nat.mul_le_mul_left _ hx').trans (G_ge hx q)
  have ht : Nat.log 2 x < q/k := Nat.log_lt_of_lt_pow hx.ne' (by omega)
  have hp : Within x 1 (C * Nat.log 2 x) := by
    by_cases hx2 : 2 ≤ x
    · obtain ⟨a,b,p,hab⟩ := steps_runs (tau_attained hx)
      exact ⟨a,b,p,hab.le.trans (hC x hx2)⟩
    · have he1 : x = 1 := by omega
      subst x
      exact ⟨0,0,.nil 1,by omega⟩
  obtain ⟨a,b,p,hp⟩ := hp
  have hk : (C+3)*(q/k) ≤ q := Nat.mul_div_le q k
  rw [Nat.add_mul] at hk
  have hm := Nat.mul_le_mul_left C ht.le
  have hgap : 3*(q/k) ≤ q-a := by omega
  have hg : 3^a ≤ 2^b := by
    have hl := (product_bounds p hx).1
    rw [Nat.mul_one] at hl
    exact (Nat.le_mul_of_pos_right _ hx).trans hl
  have p' := p.append (pad_one (q-a))
  rw [Nat.add_sub_of_le (by omega : a ≤ q)] at p'
  apply le_trans _ (le_G hx p')
  rw [Nat.mul_one,pow_add]
  have hyp := Nat.mul_le_mul hg (extra_gain hgap)
  rw [← Nat.mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : a ≤ q)] at hyp
  exact hyp


theorem half_log {x z K : ℕ} (hz : 0 < z) (h16 : 16 ≤ Nat.log 2 x)
    (hk : K ≤ Nat.log 2 x) (hle : z ≤ K * Nat.log 2 x) :
    2 * Nat.log 2 z ≤ Nat.log 2 x := by
  have hl : z ≤ (Nat.log 2 x)^2 := hle.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hk)
  have hm := (Nat.pow_log_le_self 2 hz.ne').trans hl
  have hp := Nat.pow_le_pow_left hm 2
  rw [← pow_mul,← pow_mul,Nat.mul_comm (Nat.log 2 z)] at hp
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hp.trans (log_four h16))

theorem descent_of_growth (h : Exponential) :
    ∃ K : ℕ, ∀ x : ℕ, 2 ≤ x →
      ∃ z, Within x z ((3*K+1)*Nat.log 2 x) ∧ z ≤ K*Nat.log 2 x := by
  obtain ⟨k,q₀,hk,hm⟩ := h
  refine ⟨3*k+q₀,?_⟩
  intro x hx
  let L := Nat.log 2 x
  let q := k*(L+2)+q₀
  have hq : q₀ ≤ q := by omega
  have hL : 1 ≤ L := Nat.log_pos (by decide) hx
  have hbound : q ≤ (3*k+q₀)*L := by
    have hkL := Nat.mul_le_mul_left k hL
    have hqL := Nat.mul_le_mul_left q₀ hL
    unfold q
    rw [Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
    omega
  have ht : L+2 ≤ q/k := (Nat.le_div_iff_mul_le hk).mpr (by
    rw [Nat.mul_comm]
    exact Nat.le_add_right _ _)
  have h₂ : 2*x ≤ 2^(q/k) := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide) ht)
    rw [show L+2 = (L+1)+1 by omega,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1<2) x).le
  have hg : 2*3^q*x ≤ G x q := by
    rw [Nat.mul_comm 2,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ h₂).trans ((hm q hq).trans (m_le_G (by omega) q))
  obtain ⟨z,p,hz⟩ := compact (by omega) hg
  refine ⟨z,p.weaken ?_,hz.trans hbound⟩
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 hbound) _

theorem uniform_of_growth (h : Exponential) : Uniform := by
  obtain ⟨K,hK⟩ := descent_of_growth h
  obtain ⟨M,hM⟩ := small_bound (2^(16+K))
  let C := M+2*(3*K+1)
  have bound : ∀ x : ℕ, 0 < x → Within x 1 (C*Nat.log 2 x) := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx
      by_cases h2 : 2 ≤ x
      swap
      · have he : x = 1 := by omega
        subst x
        exact ⟨0,0,.nil 1,by omega⟩
      have hp := Nat.log_pos (by decide : 1<2) h2
      by_cases small : x ≤ 2^(16+K)
      · exact (hM x hx small).weaken
          ((show M ≤ C by omega).trans (Nat.le_mul_of_pos_right C hp))
      have hl : 16+K ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) (by omega)
      obtain ⟨z,p,hz⟩ := hK x h2
      have hz' := p.pos hx
      have hlog := half_log hz' (by omega : 16 ≤ Nat.log 2 x) (by omega) hz
      have hlt : z < x := by
        by_contra! hn
        have hle := Nat.log_mono_right (b:=2) hn
        omega
      apply (p.append (ih z hlt hz')).weaken
      have hw := Nat.mul_le_mul_left C hlog
      have hf := Nat.mul_le_mul_right (Nat.log 2 x) (show 2*(3*K+1) ≤ C by omega)
      rw [← Nat.mul_assoc,Nat.mul_comm C, Nat.mul_assoc] at hw
      rw [Nat.mul_assoc] at hf
      omega
  refine ⟨C,?_⟩
  intro x hx
  obtain ⟨a,b,p,hb⟩ := bound x (by omega)
  exact (tau_le (by omega) (runs_steps p (by omega))).trans hb

theorem uniform_iff_growth : Uniform ↔ Exponential :=
  ⟨growth_of_uniform, uniform_of_growth⟩

end Bounds
