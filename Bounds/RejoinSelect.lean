import Bounds.RejoinLevels
import Bounds.RejoinFee

/-! Many distinct intermediate horizons have a comparison of
bounded displacement, even on a path selected using all the bits. -/
noncomputable section
namespace Bounds.Rejoin
open RelaxedCollatz Density Finset

variable {x i n a r C E : ℕ}

lemma room {t : ℕ} (ht : 9*t ≤ 5*n) (hr : 100*r ≤ n) :
    3^t*2^(2*r) ≤ 2^n := by
  apply le_of_pow_le_pow_left₀ (n:=5) (by omega) (by positivity)
  rw [mul_pow,←pow_mul,mul_comm t,pow_mul,←pow_mul 2,←pow_mul 2]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) t))
  rw [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma room_prof (ht : 9*changeUp x i n ≤ 5*n) (hr : 100*r ≤ n) :
    2^(2*r) ≤ prof x i n := by
  unfold prof ratio
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast room ht hr

lemma levels (h : 2^(2*r) ≤ prof x i a) :
    (∀ j < r, cut x i j ≤ a ∧ 2^(2*j+1) ≤ prof x i (cut x i j) ∧
      prof x i (cut x i j) ≤ 2^(2*j+2)) ∧
    (∀ j < r, 1 ≤ prof x i (cut x i j) ∧ prof x i (cut x i j) ≤ 2^(2*r)) ∧
    (∀ j : ℕ, j+1 < r → 2*prof x i (cut x i j) ≤ prof x i (cut x i (j+1))) ∧
    Set.InjOn (cut x i) ↑(range r) := by
  have hc (j : ℕ) (hj : j < r) := cut_spec (j:=j) ((pow_le_pow_right₀
    (by norm_num : (1:ℚ) ≤ 2) (show 2*j+1 ≤ 2*r by omega)).trans h)
  refine ⟨hc,?_,?_,?_⟩
  · intro j hj
    exact ⟨(one_le_pow₀ (by norm_num)).trans (hc j hj).2.1,
      (hc j hj).2.2.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
  · intro j hj
    apply le_trans _ (hc _ hj).2.1
    rw [show 2*(j+1)+1 = 2*j+2+1 by omega,pow_succ']
    exact mul_le_mul_of_nonneg_left (hc j (by omega)).2.2 (by norm_num)
  · have ht (j k : ℕ) (hj : j < r) (hk : k < r) (hjk : j < k) :
        cut x i j ≠ cut x i k := by
      intro he
      have h₁ := (hc j hj).2.2
      rw [he] at h₁
      exact (pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2)
        (show 2*j+2 < 2*k+1 by omega)).not_ge ((hc k hk).2.1.trans h₁)
    intro j hj k hk he
    have hl := mem_range.mp hj
    have hu := mem_range.mp hk
    rcases lt_trichotomy j k with h|h|h
    · exact (ht j k hl hu h he).elim
    · exact h
    exact (ht k j hu hl h he.symm).elim

lemma abundant (cost : ℕ → ℕ) (he : 0 < E)
    (h : 2 * ∑ j ∈ range r, cost j ≤ E*r) :
    ∃ S : Finset ℕ, S ⊆ range r ∧ r ≤ 2*S.card ∧ ∀ j ∈ S, cost j ≤ E := by
  let S := (range r).filter fun j => cost j ≤ E
  have hp : E * ((range r) \ S).card ≤ ∑ j ∈ range r, cost j := by
    have hh : ∀ j ∈ (range r) \ S, E ≤ cost j := by
      intro j hj
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hj
      exact le_of_not_ge fun h => h₂ (mem_filter.mpr ⟨h₁,h⟩)
    apply le_trans (b:=∑ _j ∈ (range r) \ S, E)
    · simp [mul_comm]
    exact (Finset.sum_le_sum hh).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (by intros;omega))
  have hs : S ⊆ range r := filter_subset ..
  have ht : 2*((range r) \ S).card ≤ r := by
    apply le_of_mul_le_mul_left _ he
    rw [mul_left_comm E]
    exact (Nat.mul_le_mul_left 2 hp).trans h
  rw [card_sdiff_of_subset hs,card_range] at ht
  exact ⟨S,hs,by omega,fun _ hj => (mem_filter.mp hj).2⟩

theorem select (h : Crossings) :
    ∀ Q : ℕ, 1 ≤ Q → ∃ E : ℕ, ∀ n : ℕ, 200*Q ≤ n → ∀ i x : ℕ,
      9*changeUp x i (n/Q) ≤ 5*(n/Q) → 9*changeUp x i n ≤ 5*n →
      ∃ S : Finset ℕ, S ⊆ range (n/Q+1) ∧ n/Q+1 ≤ 10000*S.card ∧
        ∀ s ∈ S, ready x i n s E := by
  obtain ⟨C,hC⟩ := h
  intro Q hQ
  let E := 1000*(C+1)*Q
  refine ⟨E,?_⟩
  intro n hn i x h₁ h₂
  let a := n/Q
  let r := a/100
  have hr : 100*r ≤ a := Nat.mul_div_le a 100
  have ha : 200 ≤ a := (Nat.le_div_iff_mul_le hQ).mpr hn
  have har : a < (r+1)*100 := (Nat.div_lt_iff_lt_mul (by decide)).mp (Nat.lt_succ_self r)
  have hqr : n ≤ 500*r*Q := by
    have hq : n < (a+1)*Q := (Nat.div_lt_iff_lt_mul hQ).mp (Nat.lt_succ_self a)
    exact hq.le.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨hs,hw,hw',hinj⟩ := levels (room_prof h₁ hr)
  have hb : best (i+n) x ≤ best i x+changeUp x i n := by unfold changeUp;omega
  obtain ⟨cost,hg,hu⟩ := hC (room h₂ (hr.trans (Nat.div_le_self ..))) hb hw hw'
  have hm : 2*(∑ j ∈ range r, cost j) ≤ E*r := by
    apply le_trans (Nat.mul_le_mul_left 2 hu)
    apply le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C hqr))
    unfold E
    nlinarith only [Nat.zero_le (Q*r)]
  have hp : 0 < E := by unfold E; positivity
  obtain ⟨T,hT,ht,he⟩ := abundant cost hp hm
  refine ⟨T.image (cut x i),?_,?_,?_⟩
  · intro s hs'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hs'
    exact mem_range.mpr (Nat.lt_succ_of_le (hs j (mem_range.mp (hT hj))).1)
  · rw [card_image_of_injOn (hinj.mono (show (↑T : Set ℕ) ⊆ ↑(range r) from hT))]
    change a+1 ≤ _
    omega
  · intro s hs'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hs'
    exact Gate.mono (cut_ready (hs j (mem_range.mp (hT hj))).2.1 (hg j (hT hj))) le_rfl (he j hj)

end Bounds.Rejoin
