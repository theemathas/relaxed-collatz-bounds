import Bounds.EntropyGridMixed
import Bounds.LadderSample

/-! Sampling a sparse equality at an additive array of positions.
At each cut, all terms on the near side have their denominators
cleared. The other side supplies the needed powers of two. -/

noncomputable section
namespace Bounds.Entropy.Grid
open Finset RelaxedCollatz Ladder

/-- A displayed sparse expansion, so that the positions j of this
specific representation remain accessible in the conclusion. -/
structure Display (x B R J : ℕ) where
  D : ℕ
  y : ℕ
  a : ℕ
  i : Fin J → ℕ
  j : Fin J → ℕ
  c : Fin J → ℤ
  count : J ≤ 2^R
  pos : 0 < D
  size : D ≤ 2^R
  digits : ∀ u, (c u).natAbs ≤ 2^R
  low : ∀ u, 1 ≤ (2:ℚ)^R*ratio (i u) (j u)
  high : ∀ u, ratio (i u) (j u) ≤ 2^R
  eqn : (D:ℚ)*x + ∑ u, (c u:ℚ)*ratio (i u) (j u) = D*ratio a B*y

variable {J K L x y a B R X w n m k k' : ℕ}

lemma display (hs : SparseEq J K L x y a B) (hJ : J ≤ 2^R) (hK : K ≤ 2^R) :
    Nonempty (Display x B R J) := by
  obtain ⟨D,c,i,j,hD,hD',ht,he⟩ := hs
  have hk : (K:ℚ) ≤ 2^R := by exact_mod_cast hK
  exact ⟨⟨D,y,a,i,j,c,hJ,hD,hD'.trans hK,fun u => (ht u).1.trans hK,
    fun u => (ht u).2.2.2.1.trans (mul_le_mul_of_nonneg_right hk
      (RelaxedCollatz.ratio_pos _ _).le),
    fun u => (ht u).2.2.2.2.trans hk,he⟩⟩

def factor (n R w : ℕ) := scale n * 2^(w+1)*3^(R+w)

private lemma factor_bounds (n R w : ℕ) :
    1 ≤ factor n R w ∧ factor n R w ≤ 2^(2*R+3*w+3) := by
  unfold factor
  refine ⟨one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (scale_lo _) (one_le_pow₀ (by norm_num)))
      (one_le_pow₀ (by norm_num)),?_⟩
  calc
    _ ≤ 2^2*2^(w+1)*(2^2)^(R+w) :=
      mul_le_mul (mul_le_mul_of_nonneg_right ((scale_hi _).trans (by norm_num))
        (by positivity)) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
          (by positivity) (by positivity)
    _ = _ := by
      rw [← pow_mul,← pow_add,← pow_add]
      congr 1
      ring

lemma amplitude (E : Display x B R J) (hx : 2^X ≤ x) (hx' : x ≤ 2^(X+1))
    (n w : ℕ) :
    2^X ≤ |factor n R w * (E.D*x)| ∧
    |factor n R w * (E.D*x)| ≤ 2^(X+(5*R+3*w+7)) := by
  obtain ⟨hf,hf'⟩ := factor_bounds n R w
  rw [abs_of_nonneg (mul_nonneg (zero_le_one.trans hf) (by positivity))]
  constructor
  · exact (show (2:ℚ)^X ≤ x by exact_mod_cast hx).trans
      ((le_mul_of_one_le_left (Nat.cast_nonneg x) (by exact_mod_cast E.pos :
        (1:ℚ) ≤ E.D)).trans (le_mul_of_one_le_left (by positivity) hf))
  · refine (mul_le_mul hf' (mul_le_mul (by exact_mod_cast E.size :
      (E.D:ℚ) ≤ 2^R) (by exact_mod_cast hx' : (x:ℚ) ≤ 2^(X+1))
        (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
    rw [← pow_add,← pow_add]
    exact exp_mono (by omega)

private lemma early_size (E : Display x B R J) (u : ℕ) :
    |early E.c E.i E.j 0 u| ≤ 2^(3*R) := by
  unfold early
  rw [show 3*R = R+(R+R) by omega]
  apply exp_sum
  · exact (card_filter_le _ _).trans (by simpa using E.count)
  intro i _
  apply exp_mul
  · rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast E.digits i
  · rw [abs_of_pos (RelaxedCollatz.ratio_pos _ _)]
    exact E.high _

private lemma cleared (E : Display x B R J) {u : Fin J}
    (hu : E.j u ≤ n+m+k+w) :
    E.i u ≤ lift n+lift m+lift k+(R+w) := by
  have hs := E.low u
  rw [ratio,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at hs
  have hs' : 3^E.i u ≤ 2^R*2^E.j u := by exact_mod_cast hs
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
  calc
    _ ≤ 2^(n+m+k+(R+w)) := by
      rw [← pow_add] at hs'
      exact hs'.trans (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := by
      simp only [pow_add]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (lift_hi _) (lift_hi _)) (lift_hi _))
        (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) R)
          (Nat.pow_le_pow_left (by decide : 2≤3) w))

private lemma rescale {u e : ℕ} (hk : k ≤ k') (he : e+(n+m+k') = w+1+u) :
    (2:ℚ)^(k'-k) * (2^e * (3^(lift n+lift m+lift k+(R+w))/2^u)) =
      factor n R w * scale m * scale k := by
  have h₂ : (2:ℚ)^(k'-k)*2^e*2^n*2^m*2^k = 2^(w+1)*2^u := by
    simp only [← pow_add]
    congr 1
    omega
  unfold factor scale
  rw [pow_add (3:ℚ) _ (R+w),pow_add (3:ℚ) _ (lift k),pow_add (3:ℚ) _ (lift m)]
  field_simp
  linear_combination h₂

/-- A sample comparing two successive cuts k,k'. -/
theorem sample (E : Display x B R J) (hk : k ≤ k') (hu : n+m+k' ≤ B)
    (hgap : ∀ i, E.j i ≤ n+m+k+w ∨ n+m+k' ≤ E.j i+w) :
    ∃ z : ℤ, |(2:ℚ)^(k'-k)*z - factor n R w * (E.D*x)*scale m*scale k| ≤
      2^(5*R+3*w+7) := by
  let u := n+m+k'-(w+1)
  let e := w+1+u-(n+m+k')
  have hclear (i) (hi : E.j i + 0 ≤ u) :
      E.i i ≤ lift n+lift m+lift k+(R+w) := by
    apply cleared E
    rcases hgap i with hh|hh
    · exact hh
    · unfold u at hi
      omega
  have hs : Separated 0 E.j u := by
    intro i
    simp only [Nat.add_zero]
    exact le_total _ _
  obtain ⟨z,hz⟩ := divisible E.eqn
    (fun i => le_sup (f:=E.i) (mem_univ i)) (by unfold u; omega : u+0 ≤ B) hs hclear
  rw [pow_zero,one_mul] at hz
  refine ⟨2^e*z,?_⟩
  push_cast
  let F := factor n R w * scale m * scale k
  have he : e+(n+m+k') = w+1+u := by unfold e u; omega
  have hid : (2:ℚ)^(k'-k)*(2^e*z) = F*((E.D:ℚ)*x + early E.c E.i E.j 0 u) := by
    unfold F
    rw [← hz,← mul_assoc ((2:ℚ)^e),← mul_assoc,rescale hk he]
  rw [hid,show factor n R w * (E.D*x)*scale m*scale k = F*(E.D*x) by unfold F; ring,
    mul_add,add_sub_cancel_left]
  refine (exp_mul (a:=2*R+3*w+7) ?_ (early_size E u)).trans (exp_mono (by omega))
  have hf := factor_bounds n R w
  unfold F
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hf.1)
    (zero_le_one.trans (scale_lo _))) (zero_le_one.trans (scale_lo _)))]
  calc
    _ ≤ 2^(2*R+3*w+3)*2^2*2^2 := mul_le_mul
      (mul_le_mul hf.2 ((scale_hi _).trans (by norm_num))
        (zero_le_one.trans (scale_lo _)) (by positivity))
      ((scale_hi _).trans (by norm_num)) (zero_le_one.trans (scale_lo _)) (by positivity)
    _ = _ := by rw [← pow_add,← pow_add]

end Bounds.Entropy.Grid
