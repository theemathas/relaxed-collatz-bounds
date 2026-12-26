import Bounds.LadderDivisibility
import Bounds.LadderStep
import Bounds.LadderSampleRuns

/-!
# Near-multiples supplied by a sparse expansion

We keep the powers of two in bit units. The sampling multiplier
3^q / 2^b can drift by n bits in either direction over n samples.
A margin bigger than this plus the coefficient budget suffices.
-/

namespace Bounds.Ladder
open Finset RelaxedCollatz

theorem exp_mono {m n : ℕ} (h : m ≤ n) : (2:ℚ)^m ≤ 2^n :=
  pow_le_pow_right₀ (by norm_num) h

private theorem early_bound {J K R : ℕ} {c : Fin J → ℤ} {i j : Fin J → ℕ}
    (hJ : J ≤ 2^R) (hK : K ≤ 2^R)
    (ht : ∀ u, (c u).natAbs ≤ K ∧ ratio (i u) (j u) ≤ K) (G b : ℕ) :
    |early c i j G b| ≤ 2^(3*R) := by
  unfold early
  rw [show 3*R = R+(R+R) by omega]
  apply exp_sum
  · exact (card_filter_le _ _).trans (by simpa using hJ)
  intro u _
  apply exp_mul
  · have h : |c u| ≤ (2:ℤ)^R := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast (ht u).1.trans hK
    exact_mod_cast h
  · rw [abs_of_pos (RelaxedCollatz.ratio_pos _ _)]
    exact (ht u).2.trans (by exact_mod_cast hK)

private theorem denominator_le {K R n G i j q b : ℕ}
    (hK : K ≤ 2^R) (hG : R+n ≤ G) (hj : j+G ≤ b)
    (ht : 1 ≤ K * ratio i j)
    (hq : 1 ≤ (3:ℚ)^q / 2^b * 2^n) :
    i ≤ q := by
  have hm : (3:ℚ)^i ≤ K*2^j := by
    rw [ratio, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul] at ht
    exact ht
  have hb : (2:ℚ)^b ≤ 3^q * 2^n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul] at hq
    exact hq
  apply le_of_not_gt
  intro h
  have hpow := pow_lt_pow_right₀ (show (1:ℚ) < 3 by norm_num) h
  apply (mul_lt_mul_of_pos_right hpow (show 0 < (2:ℚ)^n by positivity)).not_ge
  calc
    (3:ℚ)^i * 2^n ≤ (K * 2^j) * 2^n := mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ (2^R * 2^j) * 2^n := by gcongr; exact_mod_cast hK
    _ = 2^(R+j+n) := by rw [← pow_add,← pow_add]
    _ ≤ 2^b := exp_mono (by omega)
    _ ≤ _ := hb

private theorem one_sample {J K L R n a B D x y q b G W : ℕ}
    {c : Fin J → ℤ} {i j : Fin J → ℕ}
    (hJ : J ≤ 2^R) (hK : K ≤ 2^R) (hG : R+n ≤ G) (hW : n+2+3*R ≤ W)
    (ht : ∀ u, (c u).natAbs ≤ K ∧ i u ≤ K*(L+1) ∧ j u ≤ K*(L+1) ∧
      1 ≤ K * ratio (i u) (j u) ∧ ratio (i u) (j u) ≤ K)
    (he : (D:ℚ)*x + ∑ u, (c u:ℚ)*ratio (i u) (j u) = D * ratio a B * y)
    (hB : b+G ≤ B) (hs : Separated G j b)
    (hq : 1 ≤ (3:ℚ)^q / 2^b * 2^n) (hq' : (3:ℚ)^q / 2^b ≤ 2^(n+2)) :
    Near G W ((3:ℚ)^q / 2^b * (D*x)) := by
  have hi : ∀ u, j u + G ≤ b → i u ≤ q :=
    fun u h => denominator_le hK hG h (ht u).2.2.2.1 hq
  obtain ⟨z,hz⟩ := divisible he (fun u => (ht u).2.1) hB hs hi
  have hu := early_bound (i:=i) (j:=j) (c:=c) hJ hK
    (fun u => ⟨(ht u).1,(ht u).2.2.2.2⟩) G b
  have hq'' : |(3:ℚ)^q / 2^b| ≤ 2^(n+2) := by
    rw [abs_of_pos (by positivity)]
    exact hq'
  refine ⟨z,?_⟩
  rw [abs_sub_comm, ← hz,mul_add,add_sub_cancel_left]
  exact (exp_mul hq'' hu).trans (exp_mono hW)

private def scaleAt (q b : ℕ) : ℚ := 3^q / 2^b

private theorem scale_pos (q b : ℕ) : 0 < scaleAt q b := by
  unfold scaleAt
  positivity

private theorem anchor (b : ℕ) :
    ∃ q, 1 ≤ scaleAt q b ∧ scaleAt q b ≤ 3 := by
  let q := Nat.clog 3 (2^b)
  refine ⟨q, ?_, ?_⟩
  · rw [scaleAt,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 3) (2^b)
  rw [scaleAt,div_le_iff₀ (by positivity)]
  suffices h : (3:ℕ)^q ≤ 3*2^b by exact_mod_cast h
  by_cases hp : 1 < (2:ℕ)^b
  · have hq : 0 < q := Nat.clog_pos (by decide) hp
    have hu : (3:ℕ)^(q-1) < 2^b := Nat.pow_pred_clog_lt_self (by decide) hp
    rw [show q=q-1+1 by omega,pow_succ']
    omega
  · have hq : q = 0 := Nat.clog_of_right_le_one (by omega) _
    rw [hq,pow_zero]
    have : 0 < (2:ℕ)^b := by positivity
    omega

private theorem scale_step (q b t v u : ℕ) :
    scaleAt (q+t*u) (b+v*u) * ratio t v ^ u = scaleAt q b := by
  simp only [scaleAt, ratio, pow_add, pow_mul, div_pow]
  field_simp

private theorem drift {q b t v u n : ℕ} {r : ℚ}
    (ha : 1 ≤ scaleAt q b) (ha' : scaleAt q b ≤ 3)
    (hr : 1 < r) (hu : r ≤ 2) (ho : ratio t v = r ∨ ratio t v * r = 1)
    (hi : u < n) :
    1 ≤ scaleAt (q+t*u) (b+v*u) * 2^n ∧
      scaleAt (q+t*u) (b+v*u) ≤ 2^(n+2) := by
  have hf : 1 ≤ 2 * ratio t v ∧ ratio t v ≤ 2 := by
    rcases ho with h|h
    · rw [h]; constructor <;> linarith
    · have hp := RelaxedCollatz.ratio_pos t v
      constructor <;> linarith [mul_le_mul_of_nonneg_left hu hp.le,
        mul_le_mul_of_nonneg_left hr.le hp.le]
  have hp := scale_pos (q+t*u) (b+v*u)
  have hupper : ratio t v ^ u ≤ 2^n :=
    (pow_le_pow_left₀ (RelaxedCollatz.ratio_pos _ _).le hf.2 _).trans (exp_mono hi.le)
  constructor
  · rw [← scale_step q b t v u] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left hupper hp.le)
  calc
    _ ≤ scaleAt (q+t*u) (b+v*u) * (2 * ratio t v)^u :=
      le_mul_of_one_le_right hp.le (one_le_pow₀ hf.1)
    _ = 2^u * scaleAt q b := by rw [mul_pow,mul_left_comm,scale_step]
    _ ≤ 2^n * 2^2 := mul_le_mul (exp_mono hi.le)
      (ha'.trans (by norm_num)) (scale_pos _ _).le (by positivity)
    _ = _ := (pow_add _ _ _).symm

private theorem sample_size {D x R n L : ℕ} {A : ℚ}
    (hD : 0 < D) (hD' : D ≤ 2^R) (hn : R+n+3 ≤ L) (hn' : 2*n ≤ L)
    (hx : 2^L ≤ x) (hx' : x ≤ 2^(L+1))
    (ha : 1 ≤ A*2^n) (ha' : A ≤ 2^(n+2)) (hA : 0 < A) :
    2^(L/2) ≤ A * (D*x) ∧ |A * (D*x)| ≤ 2^(2*L) := by
  have hxq : (2:ℚ)^L ≤ x := by exact_mod_cast hx
  have hDq : 1 ≤ (D:ℚ) := by exact_mod_cast hD
  constructor
  · calc
      _ ≤ 2^(L/2) * (A*2^n) := le_mul_of_one_le_right (by positivity) ha
      _ = A * 2^(L/2+n) := by rw [pow_add,mul_left_comm]
      _ ≤ A * x := mul_le_mul_of_nonneg_left ((exp_mono (by omega)).trans hxq) hA.le
      _ ≤ A * (D*x) := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (by positivity) hDq) hA.le
  · rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ (2:ℚ)^(n+2) * (2^R * 2^(L+1)) := mul_le_mul ha'
        (mul_le_mul (by exact_mod_cast hD') (by exact_mod_cast hx')
          (Nat.cast_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ ≤ (2:ℚ)^(2*L) := by rw [← pow_add,← pow_add]; exact exp_mono (by omega)

private theorem orient {n t v : ℕ} {r : ℚ}
    (hn : 0 < n) (q b : ℕ) (ho : ratio t v = r ∨ ratio t v * r = 1) :
    ∃ k < n, ∃ f : ℕ → ℕ,
      (Monotone f ∨ Antitone f) ∧ (∀ i < n, f (f i) = i) ∧
      (∀ i < n, f i < n) ∧ (∀ i < n, ∀ j < n, f i = f j → i = j) ∧
      ∀ u < n, scaleAt (q+t*k) (b+v*k) * r^(f u) = scaleAt (q+t*u) (b+v*u) := by
  rcases ho with h|h
  · refine ⟨n-1,by omega,fun i => n-1-i,
      .inr (by intro i j h; dsimp; omega), by intro i hi; dsimp; omega,
      by intro i hi; change n-1-i < n; omega,
      by intro i hi j hj he; change n-1-i = n-1-j at he; omega, ?_⟩
    intro u hu
    apply mul_right_cancel₀ (pow_ne_zero u (RelaxedCollatz.ratio_pos t v).ne')
    rw [scale_step q b t v u, ← h, mul_assoc, ← pow_add,
      show n-1-u+u=n-1 by omega, scale_step]
  · refine ⟨0,hn,id,.inl monotone_id,fun _ _ => rfl,fun _ h => h,fun _ _ _ _ h => h,?_⟩
    intro u _
    apply mul_right_cancel₀ (pow_ne_zero u (RelaxedCollatz.ratio_pos t v).ne')
    have h' : r * ratio t v = 1 := (mul_comm _ _).trans h
    simp only [Nat.mul_zero, Nat.add_zero, id_eq]
    rw [scale_step, mul_assoc, ← mul_pow, h', one_pow, mul_one]

/-- Arithmetic transfer into a geometric progression with increasing
ratio. Reflection of sample indices handles the opposite orientation. -/
theorem sampled_with_runs {J K L R n x y a B t v G W : ℕ} {r : ℚ}
    (hsparse : SparseEq J K L x y a B)
    (hJ : J ≤ 2^R) (hK : K ≤ 2^R)
    (hx : 2^L ≤ x) (hx' : x ≤ 2^(L+1))
    (hn : 0 < n) (hL : R+n+3 ≤ L) (hL' : 2*n ≤ L)
    (hG : R+n ≤ G) (hW : n+2+3*R ≤ W)
    (hr : 1 < r) (hu : r ≤ 2) (ho : ratio t v = r ∨ ratio t v * r = 1)
    (hB : 2*(J*(2*G+1))+v*n+G ≤ B) :
    ∃ V ⊆ range n, n ≤ 2*V.card ∧ (ends V).card ≤ J+1 ∧
      ∃ T : ℚ, |T| ≤ 2^(2*L) ∧ 2^(L/2) ≤ T ∧
        ∀ i ∈ V, Near G W (T * r^i) := by
  classical
  obtain ⟨D,c,i,j,hD,hD',ht,he⟩ := hsparse
  obtain ⟨b,hb,U₀,hU₀,hd₀,hsep₀⟩ := select_half (n:=n) (G:=G) j v
  let U := (range n).filter (fun u => Separated G j (b+v*u))
  have hU : U ⊆ range n := filter_subset _ _
  have hsep (u : ℕ) (hu : u ∈ U) := (mem_filter.mp hu).2
  have hsub : U₀ ⊆ U := fun u hu => mem_filter.mpr ⟨hU₀ hu,hsep₀ u hu⟩
  have hd := hd₀.trans (Nat.mul_le_mul_left _ (card_le_card hsub))
  obtain ⟨q,ha,ha'⟩ := anchor b
  obtain ⟨k,hk,f,hmono,hinv,hf,hfi,hor⟩ := orient hn q b ho
  have hsubset : U.image f ⊆ range n := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (hf i (mem_range.mp (hU hi)))
  have hcard : (U.image f).card = U.card := card_image_of_injOn
    (fun i hi j hj h => hfi i (mem_range.mp (hU hi)) j (mem_range.mp (hU hj)) h)
  obtain ⟨hkl,hku⟩ := drift ha ha' hr hu ho hk
  obtain ⟨htl,htu⟩ := sample_size hD (hD'.trans hK) hL hL' hx hx' hkl hku (scale_pos _ _)
  have hruns : (ends (U.image f)).card ≤ J+1 := by
    apply sample_runs (G:=G) (j:=j) (F:=fun i => b+v*f i) _ hsubset
    · intro i hi
      constructor
      · intro hi'
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hi'
        rw [hinv u (mem_range.mp (hU hu))]
        exact hsep u hu
      · intro h
        exact mem_image.mpr ⟨f i,mem_filter.mpr ⟨mem_range.mpr (hf i hi),h⟩,hinv i hi⟩
    · rcases hmono with h|h
      · exact .inl (fun _ _ hij => Nat.add_le_add_left (Nat.mul_le_mul_left _ (h hij)) _)
      · exact .inr (fun _ _ hij => Nat.add_le_add_left (Nat.mul_le_mul_left _ (h hij)) _)
  refine ⟨_,hsubset,by rwa [hcard],hruns,_,htu,htl,?_⟩
  intro z hz
  obtain ⟨u,huU,rfl⟩ := mem_image.mp hz
  have hun := mem_range.mp (hU huU)
  have hb' : b + v*u + G ≤ B := by
    have := Nat.mul_le_mul_left v hun.le
    omega
  obtain ⟨hul,huu⟩ := drift ha ha' hr hu ho hun
  rw [mul_right_comm, hor u hun]
  exact one_sample hJ hK hG hW ht he hb' (hsep u huU) hul huu

theorem sampled {J K L R n x y a B t v G W : ℕ} {r : ℚ}
    (hsparse : SparseEq J K L x y a B)
    (hJ : J ≤ 2^R) (hK : K ≤ 2^R)
    (hx : 2^L ≤ x) (hx' : x ≤ 2^(L+1))
    (hn : 0 < n) (hL : R+n+3 ≤ L) (hL' : 2*n ≤ L)
    (hG : R+n ≤ G) (hW : n+2+3*R ≤ W)
    (hr : 1 < r) (hu : r ≤ 2) (ho : ratio t v = r ∨ ratio t v * r = 1)
    (hB : 2*(J*(2*G+1))+v*n+G ≤ B) :
    ∃ V ⊆ range n, n ≤ 2*V.card ∧
      ∃ T : ℚ, |T| ≤ 2^(2*L) ∧ 2^(L/2) ≤ T ∧
        ∀ i ∈ V, Near G W (T * r^i) := by
  obtain ⟨V,hV,hd,_,hw⟩ :=
    sampled_with_runs hsparse hJ hK hx hx' hn hL hL' hG hW hr hu ho hB
  exact ⟨V,hV,hd,hw⟩

end Bounds.Ladder
