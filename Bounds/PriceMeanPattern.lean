import Bounds.PriceMean

/-! A strict gap from the ordinary up rate at every finite price.
At the residue −1 every ordinary shortcut is odd. One exception
reaches the signed −7 cycle, whose ordinary shortcuts use just two
ups per three halvings. We work exclusively with natural lifts. -/

noncomputable section
namespace Bounds.Price
open Density Real Finset

theorem ordinary_expectation (b x m : ℕ) (hm : m%2 ≠ 0) :
    ∑ j ∈ range (2^b), (ups b (x+m*j) : ℝ) = (2:ℝ)^b*(b/2:ℝ) := by
  induction b generalizing x m with
  | zero => simp [ups]
  | succ b ih =>
    have even (w : ℕ) (hw : w%2 = 0) :
        ∑ j ∈ range (2^b), (ups (b+1) (w+m*(2*j)) : ℝ) = (2:ℝ)^b*(b/2:ℝ) := by
      rw [← ih (w/2) m hm]
      apply sum_congr rfl
      intro j _
      rw [ups,show w+m*(2*j)=w+2*(m*j) by ring,
        if_pos (by omega),show (w+2*(m*j))/2=w/2+m*j by omega]
    have odd (w : ℕ) (hw : w%2 ≠ 0) :
        ∑ j ∈ range (2^b), (ups (b+1) (w+m*(2*j)) : ℝ) =
          (2:ℝ)^b*(b/2:ℝ)+2^b := by
      have h (j : ℕ) : ups (b+1) (w+m*(2*j)) = ups b ((3*w+1)/2+3*m*j) + 1 := by
        rw [ups,show w+m*(2*j)=w+2*(m*j) by ring,if_neg (by omega),
          show 3*(w+2*(m*j))+1=3*w+1+2*(3*m*j) by ring,
          show (3*w+1+2*(3*m*j))/2=(3*w+1)/2+3*m*j by omega]
      simp_rw [h,Nat.cast_add,Nat.cast_one,sum_add_distrib,ih _ (3*m) (by omega)]
      simp
    rw [pow_succ',sum_even_odd]
    simp_rw [show ∀ j, x+m*(2*j+1)=x+m+m*(2*j) from fun j => by ring]
    by_cases hx : x%2 = 0
    · rw [even x hx,odd (x+m) (by omega),pow_succ]
      push_cast
      ring
    rw [odd x hx,even (x+m) (by omega),pow_succ]
    push_cast
    ring

theorem ordinary_ones (b x : ℕ) (hx : 1 ≤ x) : ups b (x*2^b-1) = b := by
  induction b generalizing x with
  | zero => simp [ups]
  | succ b ih =>
    have hp : 0 < x*2^b := by positivity
    rw [ups,pow_succ,←mul_assoc,
      if_neg (by omega),show (3*(x*2^b*2-1)+1)/2 = 3*x*2^b-1 by rw [mul_assoc 3 x]; omega]
    rw [ih (3*x) (by omega)]

theorem ordinary_cycle (k x : ℕ) (hx : 7 ≤ x) : ups (3*k) (x*2^(3*k)-7) = 2*k := by
  induction k generalizing x with
  | zero => simp [ups]
  | succ k ih =>
    let w := x*2^(3*k)
    have hw : 7 ≤ w := hx.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have h' := ih (9*x) (by omega)
    rw [mul_assoc] at h'
    change ups (3*k) (9*w-7) = 2*k at h'
    rw [Nat.mul_succ 3,pow_add,←mul_assoc x,show 2^3 = (8:ℕ) by decide]
    change ups (3*k+3) (w*8-7) = _
    rw [ups,if_neg (by omega),show (3*(w*8-7)+1)/2=12*w-10 by omega,
      ups,if_pos (by omega),show (12*w-10)/2=6*w-5 by omega,
      ups,if_neg (by omega),show (3*(6*w-5)+1)/2=9*w-7 by omega,h']
    omega

theorem shortcut (k : ℕ) :
    ∃ y, Trace (2^(3*k+1)-1) (2*k+3) (3*k+1) y 1 := by
  obtain ⟨y,q⟩ := ups_trace (3*k) (27*2^(3*k)-7)
  rw [ordinary_cycle _ _ (by decide)] at q
  have hp : 0 < 2^(3*k) := by positivity
  let x := 2^(3*k+1)-1
  have he : 3*(3*(3*x+1)+1)+1 = 2*(27*2^(3*k)-7) := by
    unfold x
    rw [pow_succ]
    omega
  have hx : x%2 ≠ 0 := by unfold x; rw [pow_succ]; omega
  have p := q.down
  rw [←he] at p
  have h₁ : (3*x+1)%2 = 0 := by omega
  have h₂ : (3*(3*x+1)+1)%2 ≠ 0 := by omega
  exact ⟨y,by simpa [hx,h₁,h₂] using p.up.up.up⟩

theorem μ_lt_half (t : ℝ) (ht : 0 ≤ t) : μ t < 1/2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (t+2)
  let b := 3*k+1
  have hb : 0 < b := by unfold b; omega
  have hw : A t b (2^b-1) < ups b (2^b-1) := by
    obtain ⟨y,q⟩ := shortcut k
    have h := ordinary_ones b 1 (by decide)
    rw [one_mul] at h
    rw [h]
    apply (A_le t ht q).trans_lt
    unfold b
    push_cast
    linarith only [hk]
  have hsum : (∑ x ∈ range (2^b), A t b x) < ∑ x ∈ range (2^b), (ups b x:ℝ) := by
    apply sum_lt_sum (fun x _ => A_ordinary t b x)
    have : 0 < 2^b := by positivity
    exact ⟨2^b-1,mem_range.mpr (by omega),hw⟩
  have h := ordinary_expectation b 0 1 (by decide)
  simp only [one_mul,zero_add] at h
  rw [h] at hsum
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ b)
  refine (μ_mean t ht b).trans_lt ?_
  rw [mean,avg,div_lt_iff₀ (by positivity)]
  simpa only [mul_comm,mul_left_comm,mul_assoc,div_eq_mul_inv,one_mul] using hsum

end Bounds.Price
