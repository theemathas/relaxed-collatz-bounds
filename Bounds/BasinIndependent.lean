import Bounds.BasinMixed
import Bounds.BasinFibre

/-!
# Independence of the basin label and initial parity observations

All estimates are relative to the mass of the conditioning event,
even when it occupies just one allowable residue. The invariant
predicate may itself be selected separately for each residue.
-/

noncomputable section
namespace Bounds.Basin
open Real Finset Density
open scoped Classical

variable {k N b e m r B C : ℕ}

structure Size (C B k N b e : ℕ) : Prop where
  large : 2^(2^(B+12*k)) ≤ N
  narrow : 2^(C*(b+e)) ≤ N

private theorem fits (h : Size (2*(C+2)) (B+1) k N b e)
    (r : ℕ) : Size C B k (length N (2^b*3^e) r) b e := by
  let L := 2^(2^(B+12*k))
  let U := 2^((C+2)*(b+e))
  have h₁ : L*L ≤ N := by
    unfold L
    rw [←pow_add,←two_mul,←pow_succ',show B+12*k+1=B+1+12*k by omega]
    exact h.large
  have h₂ : U*U ≤ N := by
    unfold U
    rw [←pow_add,←two_mul,←mul_assoc]
    exact h.narrow
  have hh : L*U ≤ N := by
    rcases le_total L U with hl|hl
    · exact (Nat.mul_le_mul_right _ hl).trans h₂
    exact (Nat.mul_le_mul_left _ hl).trans h₁
  have hm : 2^b*3^e ≤ U := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) e))
    rw [←pow_mul,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [add_mul];omega
  have he : 2^(C*(b+e)) ≤ U := Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right (b+e) (by omega : C ≤ C+2))
  have hlen (z : ℕ) (hz : z*U ≤ N) : z ≤ length N (2^b*3^e) r :=
    ((Nat.le_div_iff_mul_le (by positivity : 0<2^b*3^e)).mpr
      ((Nat.mul_le_mul_left _ hm).trans hz)).trans (length_floor ..)
  exact ⟨hlen _ hh,he.trans (hlen _ h₂)⟩

private theorem positive_class {P : ℕ → Prop} (hm : 0<m) (hr : r<m)
    (hk : 2^k ≤ N)
    (h : ∀ a < m, |mass N (fun i => P (m*i+a))/N-density P| ≤ 5*contraction^k) :
    |mass N (fun i => P (m*i+r+1))-density P*N| ≤ 6*contraction^k*N := by
  have hn : 0<N := lt_of_lt_of_le (by positivity) hk
  have hh (a : ℕ) (ha : a < m) :
      |mass N (fun i => P (m*i+a))-density P*N| ≤ 5*contraction^k*N := by
    have hu := h a ha
    rw [show mass N (fun i => P (m*i+a))/N-density P =
      (mass N (fun i => P (m*i+a))-density P*N)/N by field_simp,abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),div_le_iff₀ (by positivity)] at hu
    exact hu
  have hu : 1 ≤ contraction^k*N := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (rough k) (Nat.cast_nonneg (α:=ℝ) N))
    rw [div_mul_eq_mul_div,one_mul,one_le_div (by positivity)]
    exact_mod_cast hk
  rcases lt_or_eq_of_le (show r+1 ≤ m by omega) with h₁|h₁
  · simp_rw [Nat.add_assoc]
    linarith only [hh _ h₁,hu]
  have he : (fun i => P (m*i+r+1)) = (fun i => P (m*(i+1)+0)) := by
    funext i
    rw [add_assoc,h₁,mul_add,mul_one,add_zero]
  rw [he]
  have ho := positive_mass N (fun i => P (m*i+0))
  apply le_trans (abs_sub_le _ (mass N (fun i => P (m*i+0))) _)
  linarith only [ho,hh _ hm,hu]

theorem decoupled :
    ∃ C B : ℕ, 0<C ∧ ∀ k N b e : ℕ, Size C B k N b e →
    let m := 2^b*3^e
    ∀ (P : ℕ → ℕ → Prop), (∀ a, Stable (P a)) → ∀ E : ℕ → Prop,
      |mass N (fun i => E ((i+1)%m) ∧ P ((i+1)%m) (i+1)) -
        (∑ i ∈ range N, if E ((i+1)%m) then density (P ((i+1)%m)) else 0)| ≤
      6*contraction^k * mass N (fun i => E ((i+1)%m)) := by
  obtain ⟨C,B,hC,h⟩ := mixed
  refine ⟨2*(C+2),B+1,by positivity,?_⟩
  intro k N b e hn m P hp E
  have hm : 0<m := by unfold m;positivity
  rw [mass_eq,mass_eq,split_classes hm N,split_classes hm N,split_classes hm N,
    ←sum_sub_distrib,mul_sum]
  apply le_trans (abs_sum_le_sum_abs ..)
  refine sum_le_sum fun r hr => ?_
  let L := length N m r
  let a := (r+1)%m
  have hh (i : ℕ) : (m*i+r+1)%m=a := by
    rw [add_assoc,add_comm,Nat.add_mul_mod_self_left]
  simp only [hh]
  by_cases he : E a
  · have hs : Size C B k L b e := fits hn r
    have hk : 2^k ≤ L :=
      le_trans (Nat.pow_le_pow_right (by decide : 0<2)
        (le_trans (by omega : k ≤ B+12*k) Nat.lt_two_pow_self.le)) hs.large
    have hu := positive_class (P:=P a) hm (mem_range.mp hr) hk
      (fun u hu => h k L b e u hs.large hs.narrow hu _ (hp a))
    rw [mass_eq] at hu
    simp only [he,true_and,if_true,sum_const,card_range,nsmul_eq_mul,mul_one]
    rw [mul_comm _ (density _)]
    exact hu
  have hc := contraction_pos
  simp [he]

theorem independence :
    ∃ C B : ℕ, 0<C ∧ ∀ k N b e : ℕ, Size C B k N b e →
      ∀ P, Stable P → ∀ E : ℕ → Prop, (∀ i, E i ↔ E (i%(2^b*3^e))) →
      |mass N (fun i => E (i+1) ∧ P (i+1)) -
        density P * mass N (fun i => E (i+1))| ≤
      6*contraction^k * mass N (fun i => E (i+1)) := by
  obtain ⟨C,B,hC,h⟩ := decoupled
  refine ⟨C,B,hC,?_⟩
  intro k N b e hn P hp E he
  have hu := h k N b e hn (fun _ => P) (fun _ => hp) E
  have hs : ∀ i, E ((i+1)%(2^b*3^e)) ↔ E (i+1) := fun i => (he _).symm
  simp only [hs] at hu
  have hm : density P * mass N (fun i => E (i+1)) =
      ∑ i ∈ range N, if E (i+1) then density P else 0 := by
    rw [mass_eq,mul_sum]
    simp
  rw [hm]
  exact hu

/-- Arbitrary conditioning jointly on the first b parities of both
ordinary clocks and on the initial residue modulo 3^e. -/
theorem parity_independent :
    ∃ C B : ℕ, 0<C ∧ ∀ k N b e : ℕ, Size C B k N b e →
      ∀ P, Stable P → ∀ A : (Fin b → ℕ) → (Fin b → ℕ) → ℕ → Prop,
        let E := fun x => A (parities Prefix.ordinary b x) (parities Coupling.move b x) (x%3^e)
        |mass N (fun i => E (i+1) ∧ P (i+1)) -
          density P * mass N (fun i => E (i+1))| ≤
        6*contraction^k * mass N (fun i => E (i+1)) := by
  obtain ⟨C,B,hC,h⟩ := independence
  refine ⟨C,B,hC,?_⟩
  intro k N b e hn P hp A E
  apply h k N b e hn P hp E
  intro i
  unfold E
  rw [←ordinary_period (dvd_mul_right _ (3^e)),←shortcut_period (dvd_mul_right _ (3^e)),
    Nat.mod_mod_of_dvd i (dvd_mul_left _ _)]

#print axioms decoupled
#print axioms parity_independent

end Bounds.Basin
