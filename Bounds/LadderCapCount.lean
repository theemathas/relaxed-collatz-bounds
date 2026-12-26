import Bounds.LadderCapPath

/-!
# Counting failures in blocks of binary residues

There is a single acceptable ternary progression for each successful low
residue. The probability estimate is uniform in the progression.
-/

noncomputable section
namespace Bounds.Cap
open Variable Density Real Finset
open scoped Classical

variable {N M W b m u z : ℕ} {B K U a d L E S V A R D : ℝ}

theorem panel (hN : 0<N) (hl : L=log N) (hB : 1≤B)
    (hb : B*(b+1:ℝ) ≤ L/2) :
    ∃ M : ℕ, 0 < M ∧ N ≤ 2^b*M ∧ 2^b*M ≤ 2*N ∧
      L/2 ≤ log M ∧ log M + b*log 2 ≤ L+1 := by
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr hN
  have hL : 0 ≤ L := by rw [hl]; exact log_nat_nonneg N
  have h₁ : b*log 2 ≤ L/2 := by
    linarith only [hb,mul_le_mul_of_nonneg_right hB (by positivity : (0:ℝ) ≤ b+1),
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
        (Nat.cast_nonneg b)]
  have h₂ : 2^b ≤ N := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [←log_le_log_iff (by positivity) hn,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    linarith only [h₁,hL,hl]
  let M := N/2^b+1
  have hm : 0 < M := Nat.succ_pos _
  have h₃ : N ≤ 2^b*M := (Nat.lt_mul_div_succ N (by positivity)).le
  have h₄ : 2^b*M ≤ 2*N := by
    unfold M
    rw [Nat.mul_succ,two_mul]
    exact Nat.add_le_add (Nat.mul_div_le _ _) h₂
  have h₅ := log_le_log hn ((Nat.cast_le (α:=ℝ)).mpr h₃)
  have h₆ := log_le_log (by positivity) ((Nat.cast_le (α:=ℝ)).mpr h₄)
  push_cast at h₅ h₆
  rw [log_mul (by positivity) (by positivity),log_pow] at h₅ h₆
  rw [log_mul (by positivity) hn.ne'] at h₆
  refine ⟨M,hm,h₃,h₄,by linarith only [hl,h₁,h₅],?_⟩
  linarith only [hl,h₆,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem average {F P : ℕ → Prop}
    (hN : N ≤ W*M) (hN' : W*M ≤ 2*N)
    (hd : 0 ≤ D) (hr : 0 ≤ R)
    (hf : mass W (fun x => ¬ F x) ≤ W*D)
    (hp : ∀ x < W, F x → mass M (fun t => P (x+W*t)) ≤ M*R) :
    mass N P ≤ 2*N*(D+R) := by
  have h₁ : (W:ℝ)*M ≤ 2*N := by exact_mod_cast hN'
  calc
    mass N P ≤ mass (W*M) P := mass_mono hN (fun _ _ h => h)
    _ ≤ mass W (fun x => ¬ F x)*M + W*(M*R) := by
      rw [rectangles,mass_eq,sum_mul,
        show (W:ℝ)*(M*R) = ∑ _x ∈ range W, (M:ℝ)*R by
          rw [sum_const,card_range,nsmul_eq_mul],←sum_add_distrib]
      refine sum_le_sum fun x hx => ?_
      by_cases h : F x
      · simpa [h] using hp x (mem_range.mp hx) h
      simpa [h] using (mass_le M (fun t => P (x+W*t))).trans
        (le_add_of_nonneg_right (by positivity : 0 ≤ (M:ℝ)*R))
    _ ≤ (W*D)*M + W*(M*R) :=
      add_le_add_left (mul_le_mul_of_nonneg_right hf (by positivity)) _
    _ = (W:ℝ)*M*(D+R) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by positivity)

def Law (B U a K : ℝ) : Prop :=
  ∀ (N e j z : ℕ) (u : ℝ), U ≤ u → B*(e+1:ℝ) ≤ log N → j ≤ 2*3^e →
    mass N (fun x => ¬ ∃ t : ℕ,
      (t:ℝ) ≤ benchmark * log (3^e*N:ℕ) + 10^14 * √(u*log (3^e*N:ℕ)) ∧
      Prefix.ordinary^[t] (3^e*x+j) ≤ 2^z) ≤ (N:ℝ)*K*(exp (-a*z) + exp (-u) + 1/log N)

theorem estimate (law : Law B U a K) (hB : 1 ≤ B) (ha : 0<a) (hK : 0<K)
    (fin : Terminal A)
    (hN : 0<N) (hl : L=log N) (hL : 1 ≤ L)
    (hv : U ≤ V) (hv' : 1 ≤ V) (hv'' : V ≤ L)
    (hz : V ≤ (z:ℝ)) (hb : B*(((340*m^2*u:ℕ):ℝ)+1) ≤ L/2)
    (he : (u:ℝ)+A*z^2 ≤ E)
    (had : 30+30*V+10^14*√(V*(2*L))+A*z^2+S ≤ (m:ℝ)*u/8)
    (hf : mass (2^(340*m^2*u)) (fun x => ¬ Variable.Front m u x) ≤
      (2:ℝ)^(340*m^2*u)*(2*exp (-V))) :
    mass N (fun x => ¬ Success E S x) ≤
      (N:ℝ)*(6*exp (-V)+2*K*(exp (-a*V)+exp (-V)+2/L)) := by
  let b := 340*m^2*u
  let P (x : ℕ) := Bulk L V x ∧ ¬ Success E S x
  obtain ⟨M,hm,h₁,h₂,h₃,h₄⟩ := panel hN hl hB hb
  have h₀ := zero_lt_one.trans_le hL
  have h₅ : 0 < log M := by linarith
  have h₆ : 1/log M ≤ 2/L := (div_le_div_iff₀ h₅ h₀).mpr (by linarith only [h₃])
  have hp : mass N P ≤ 2*N*(2*exp (-V)+K*(exp (-a*V)+exp (-V)+2/L)) := by
    apply average (F:=Variable.Front m u) h₁ h₂ (by positivity) (by positivity)
      (by push_cast; exact hf)
    intro x hx h
    obtain ⟨i,j,f,hi,hj,hf,p⟩ := front h hx
    have h₇ : B*((i:ℝ)+1) ≤ log M := by
      have hv : (i:ℝ) ≤ ((340*m^2*u:ℕ):ℝ) := by
        linarith only [hi,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg u),
          Nat.cast_nonneg (α:=ℝ) (340*m^2*u)]
      exact (mul_le_mul_of_nonneg_left (add_le_add_left hv _) (zero_le_one.trans hB)).trans
        (hb.trans h₃)
    have h₈ := law M i j z V hv h₇ hj
    refine le_trans (mass_mono le_rfl ?_) (le_trans h₈ ?_)
    · intro t _ ht hh
      obtain ⟨l,hl,hy⟩ := hh
      have hc := time hm hL h₄ (by positivity) hi (zero_le_one.trans hv') hl
      exact ht.2 (finish fin ht.1 (hv'.trans hz) (p t) hf he hc hy had (zero_le_one.trans hv'))
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add_left (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hz ha.le])) _)
      h₆) (by positivity)
  have h₇ := bulk_mass hN hl hv''
  refine le_trans (mass_mono le_rfl ?_) (le_trans
    (mass_or N (fun x => ¬ Bulk L V x) P)
    ((add_le_add h₇ hp).trans (le_of_eq (by ring))))
  intro x _ hx
  exact or_iff_not_imp_left.mpr (fun h => ⟨not_not.mp h,hx⟩)

#print axioms estimate
end Bounds.Cap
