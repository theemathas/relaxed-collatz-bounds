import Bounds.LadderTruncate
import Bounds.LadderSample

/-!
# A logarithmic saving in sparse arithmetic

Simple pigeonholing for a zero of high order now suffices. We can
leave many coefficients free because the local argument only uses
a short window beginning at the actual first nonzero moment.
-/

namespace Bounds.Ladder
open Finset

theorem span_estimate_linear {s h L n : ℕ} (hs : 1000000 ≤ s) (h₁ : s ≤ h)
    (h₂ : h ≤ L/s) (hn : n = span L h) :
    s ≤ n ∧ 16*L ≤ h*n ∧ h*n ≤ 32*L ∧ n ≤ 64*(L/s) := by
  have hpos : 0 < s := by omega
  have hsL : h*s ≤ L := (Nat.le_div_iff_mul_le hpos).mp h₂
  have hs' : s ≤ L/h := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [Nat.mul_comm])
  have hL : h ≤ L := (Nat.le_mul_of_pos_right h hpos).trans hsL
  unfold span at hn
  have htop : h*n ≤ 32*L := by
    rw [hn, mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le L h)
  refine ⟨by omega,?_,htop,?_⟩
  · rw [hn, mul_left_comm]
    have := div_half (by omega) hL
    omega
  · apply le_of_mul_le_mul_left _ hpos
    calc
      _ ≤ h*n := Nat.mul_le_mul_right n h₁
      _ ≤ 32*L := htop
      _ ≤ 64*(s*(L/s)) := by have := div_half hpos (h₁.trans hL); omega
      _ = _ := by ring


private theorem first_moment {U : Finset ℕ} {n : ℕ} (hU : U ⊆ range n)
    (hn : 4 ≤ n) (hd : n ≤ 2*U.card) :
    ∃ (p : ℕ → ℤ) (m : ℕ), n/4 ≤ m ∧ m < n ∧
      (∀ i ∈ U, |(p i:ℚ)| ≤ 2^(8*n)) ∧
      (∀ i < m, moment U (fun u => (p u:ℚ)) i = 0) ∧
      1 ≤ |moment U (fun u => (p u:ℚ)) m| := by
  have hsize : (8*n+2*n)*(n/4) < (8*n)*U.card := by
    rw [show (8*n+2*n)*(n/4) = n*(10*(n/4)) by ring,
      show 8*n*U.card = n*(8*U.card) by ring]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  obtain ⟨p,hp,hp',hz⟩ := polynomial hU hsize
  obtain ⟨k,hk,hk'⟩ := last_large hU hp (by norm_num : (0:ℚ) ≤ 1)
    (le_refl (1:ℚ))
  simp only [tilted,one_pow,mul_one] at hk'
  let f := moment U (fun i => (p i:ℚ))
  have hk0 : f k ≠ 0 := by
    intro he
    change 1 ≤ |f k| at hk'
    norm_num [he] at hk'
  have hx : ∃ i, f i ≠ 0 := ⟨k,hk0⟩
  let m := Nat.find hx
  have hm : f m ≠ 0 := Nat.find_spec hx
  have hmk : m ≤ k := Nat.find_min' hx hk0
  refine ⟨p,m,le_of_not_gt (fun h => hm (hz _ h)),hmk.trans_lt hk,hp',?_,?_⟩
  · intro i hi
    exact not_not.mp (Nat.find_min hx hi)
  · have hf : f m = ((∑ i ∈ U, p i * i.choose m:ℤ):ℚ) := by simp [f,moment]
    change 1 ≤ |f m|
    rw [hf] at hm ⊢
    exact cast_big (fun h => hm (by rw [h,Int.cast_zero]))

theorem no_log_grid {s h L n : ℕ} {U : Finset ℕ} {r T : ℚ}
    (hs : 1000000 ≤ s) (h₁ : s ≤ h) (h₂ : h ≤ L/s)
    (hn : n = span L h) (hU : U ⊆ range n) (hd : n ≤ 2*U.card)
    (hr : 1 < r) (hu : r ≤ 2) (hr' : 2^h*(r-1) ≤ 1) (hl : 1 ≤ 2^(h+2)*((r-1)/r))
    (hT : |T| ≤ 2^(2*L)) (hT' : 2^(L/2) ≤ T)
    (hg : ∀ i ∈ U, Near (gap L s) (tolerance L s) (T * r^i)) : False := by
  obtain ⟨hsn,hn₁,_,hn₂⟩ := span_estimate_linear hs h₁ h₂ hn
  obtain ⟨p,m,hm,hm',hp,hp₀,hp₁⟩ := first_moment hU (by omega) hd
  have h₃ := (scale_coarse hs (h₁.trans (h₂.trans (Nat.div_le_self _ _)))).2
  have h₄ : 2*L ≤ h*m := by
    have h₅ : h*n ≤ 8*(h*m) := by
      rw [mul_left_comm 8 h]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  exact no_local_window hU hn₂ (hs.trans h₁) h₂ h₄ hm' h₃ hr hu hr' hl hT hT' hp hp₀ hp₁ hg

end Bounds.Ladder

namespace Bounds
open Ladder

/-- The power-of-two exponent of a sparse expansion, measured at
the binary logarithm of its input. -/
theorem ladderLog {s m J K L x y a b : ℕ} (hs : 1000000 ≤ s)
    (hm : 2^(4*s) ≤ m) (hL : m ≤ L)
    (hJ : J ≤ 2^(L / s)) (hK : K ≤ 2^(L / s))
    (hx : 2^L ≤ x) (hx' : x ≤ 2^(L+1))
    (h : SparseEq J K L x y a b) :
    s*b ≤ 100000*(m+J+1)*L := by
  obtain ⟨t,v,h₀,r,hv,hh,h₁,hr,hu,hr',hl,ho⟩ := grid_step_of_degree (by omega : 3 ≤ s) (le_refl s) hm
  have hs0 : 0 < s := by omega
  have h₂ : h₀ ≤ L/s := (Nat.le_div_iff_mul_le hs0).mpr (hh.trans hL)
  let n := Ladder.span L h₀
  have hsL := h₁.trans (h₂.trans (Nat.div_le_self _ _))
  obtain ⟨hR,hR'⟩ := scale_coarse hs hsL
  obtain ⟨hsn,_,_,hn'⟩ := span_estimate_linear (n:=n) hs h₁ h₂ rfl
  have hnL : n ≤ L := by omega
  let G := gap L s
  have hG : s*G ≤ 10000*L := by
    unfold G gap
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le L s)
  by_contra! hb
  have hb' : 2*(J*(2*G+1))+v*n+G ≤ b := by
    apply le_of_mul_le_mul_left _ hs0
    refine le_trans ?_ hb.le
    calc
      _ = (2*J)*(2*(s*G)+s) + (v*s)*n + s*G := by ring
      _ ≤ (2*J)*(2*(10000*L)+L) + m*L + 10000*L := by gcongr
      _ = 40002*(J*L) + m*L + 10000*L := by ring
      _ ≤ 100000*(J*L) + 100000*(m*L) + 100000*L := by omega
      _ = _ := by ring
  obtain ⟨V,hV,hd,T,hT,hT',hg⟩ :=
    sampled (W:=tolerance L s) (n:=n) h hJ hK hx hx'
      (by omega) (by omega) (by omega) (by unfold G gap;omega)
      (by unfold tolerance;omega) hr hu ho hb'
  exact no_log_grid hs h₁ h₂ rfl hV hd hr hu hr' hl hT hT' hg

end Bounds
