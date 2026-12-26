import Bounds.ProgressionApprox

/-! Two successful samples in a short block force a small displacement
on the reduced rational grid. All distances are natural numbers. -/

namespace Bounds.Progression
open Finset
open scoped Classical

variable {A D m N p q x y z : ℕ}

theorem floor_gap (hd : 0 < D) (he : y/D%m = (y+x)/D%m) :
    ∃ k, Nat.dist x (D*m*k) ≤ D := by
  let u := y/D
  let v := (y+x)/D
  have h₀ : u ≤ v := Nat.div_le_div_right (by omega)
  have h₁ : v-u = m*(v/m-u/m) := by
    change u%m = v%m at he
    have : m*(v/m) - m*(u/m) = v-u := by
      have := Nat.mod_add_div u m
      have := Nat.mod_add_div v m
      omega
    rw [Nat.mul_sub,this]
  have h₂ : D*m*(v/m-u/m) = D*v-D*u := by rw [mul_assoc,←h₁,Nat.mul_sub]
  have h₃ : D*u ≤ y := Nat.mul_div_le _ _
  have h₄ : D*v ≤ y+x := Nat.mul_div_le _ _
  have h₅ : y < D*(u+1) := Nat.lt_mul_div_succ _ hd
  have h₆ : y+x < D*(v+1) := Nat.lt_mul_div_succ _ hd
  rw [Nat.mul_succ] at h₅ h₆
  exact ⟨v/m-u/m,by rw [h₂]; unfold Nat.dist; omega⟩

def value (B a t x : ℕ) := 3^a*(2^B*(x+1)-1)/2^(B+t)

theorem value_gap {B a t : ℕ} (he : value B a t x % m = value B a t (x+z) % m) :
    ∃ k, Nat.dist (3^a*z) (2^t*m*k) ≤ 2^t := by
  have h₀ : 2^B*(x+z+1)-1 = (2^B*(x+1)-1)+2^B*z := by
    rw [show x+z+1=x+1+z by omega,mul_add]
    have : 0 < 2^B*(x+1) := by positivity
    omega
  unfold value at he
  rw [h₀,mul_add (3^a),mul_left_comm (3^a) (2^B),pow_add] at he
  obtain ⟨k,hk⟩ := floor_gap (by positivity) he
  refine ⟨k,Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2^B)⟩
  rw [←Nat.dist_mul_left,←mul_assoc (2^B) (2^t*m),←mul_assoc (2^B) (2^t)]
  exact hk

theorem Approx.close {k : ℕ} (h : Approx A D m N p q)
    (hd : 0 < D) (hm : 0 < m) (hz : z ≤ q)
    (hk : Nat.dist (A*z) (D*m*k) ≤ D) :
    Nat.dist (p*z) (q*k) ≤ 2*q/m := by
  have h₁ : Nat.dist ((p*z)*(D*m)) ((q*A)*z) ≤ D*m := by
    rw [mul_right_comm, Nat.dist_mul_right,Nat.dist_comm]
    exact (Nat.mul_le_mul_left _ hz).trans h.fit
  have h₂ : Nat.dist ((q*A)*z) ((q*k)*(D*m)) ≤ q*D := by
    rw [mul_right_comm q k (D*m),mul_assoc,mul_assoc,Nat.dist_mul_left]
    exact Nat.mul_le_mul_left q hk
  have h₃ := (Nat.dist.triangle_inequality _ _ _).trans (Nat.add_le_add h₁ h₂)
  rw [Nat.dist_mul_right] at h₃
  rw [Nat.le_div_iff_mul_le hm]
  apply Nat.le_of_mul_le_mul_right _ hd
  rw [mul_assoc _ m D,mul_comm m D]
  linarith only [h₃,Nat.mul_le_mul_right D h.low]

theorem mod_bound {d k : ℕ} (h : Nat.dist x (q*k) ≤ d) :
    (d+x)%q ≤ 2*d := by
  unfold Nat.dist at h
  rw [show d+x = (d+x-q*k)+q*k by omega,Nat.add_mul_mod_self_left]
  exact (Nat.mod_le _ _).trans (by omega)

theorem block_card (h : Approx A D m N p q) (hd : 0 < D) (hm : 0 < m)
    (P : ℕ → Prop)
    (hs : ∀ x y, P x → P y → x ≤ y → ∃ k, Nat.dist (A*(y-x)) (D*m*k) ≤ D) :
    ((range q).filter P).card*m ≤ 5*q := by
  by_cases he : ∃ x, P x
  · let v := Nat.find he
    let d := 2*q/m
    let T := (range q).filter P
    let r := fun x => (d+p*(x-v))%q
    have hv : P v := Nat.find_spec he
    have hh (x : ℕ) (hx : x ∈ T) : x < q ∧ P x ∧ v ≤ x :=
      ⟨mem_range.mp (mem_filter.mp hx).1,(mem_filter.mp hx).2,
        Nat.find_min' he (mem_filter.mp hx).2⟩
    have h₁ : T.card ≤ (range (2*d+1)).card := by
      apply card_le_card_of_injOn r
      · intro x hx
        obtain ⟨h₀,hp,hl⟩ := hh x (mem_coe.mp hx)
        obtain ⟨k,hk⟩ := hs v x hv hp hl
        exact mem_range.mpr (Nat.lt_succ_of_le (mod_bound (h.close hd hm (by omega) hk)))
      intro x hx y hy he'
      obtain ⟨hx,_,h₁⟩ := hh x (mem_coe.mp hx)
      obtain ⟨hy,_,h₂⟩ := hh y (mem_coe.mp hy)
      have h₃ : d+p*(x-v) ≡ d+p*(y-v) [MOD q] := he'
      have h₄ := Nat.ModEq.cancel_left_of_coprime h.cop.symm
        (Nat.ModEq.add_left_cancel (Nat.ModEq.refl d) h₃)
      have h₅ := h₄.eq_of_lt_of_lt (by omega) (by omega)
      omega
    rw [card_range] at h₁
    have hd' : d*m ≤ 2*q := Nat.div_mul_le_self _ _
    apply (Nat.mul_le_mul_right m h₁).trans
    linarith only [hd',h.low]
  have h₀ : (range q).filter P = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr (fun x hx => he ⟨x,(mem_filter.mp hx).2⟩)
  simp [h₀]

end Bounds.Progression
