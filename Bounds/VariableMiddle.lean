import Bounds.VariableFirst

/-! A late first crossing forces many successful tests. The tilted
score s = 9b-16a = b + 16*(b/2-a) grows by at least one per halving
between any earlier cut and the crossing. -/

noncomputable section
namespace Bounds.Variable
open Density Real Finset

def count (s : ℝ) := ⌊s/100⌋₊

def bottom (a b M : ℕ) := 9*b-16*a-18*M

def indexSet (L : ℝ) := range ⌈20*L⌉₊

variable {A Q E L s : ℝ} {x a b y e j i z f n M : ℕ}

theorem count_low (hs : 1000 ≤ s) : s ≤ 200*count s := by
  unfold count
  linarith only [hs,Nat.lt_floor_add_one (s/100)]

theorem count_high (hs : 0 ≤ s) : 100*(count s:ℝ) ≤ s := by
  have : (count s:ℝ) ≤ s/100 := Nat.floor_le (by positivity)
  linarith only [this]

theorem extra_geometry (hb : b = j+n) (hs : 1000 ≤ remain L b)
    (hl : count (remain L b) ≤ n) (hu : n ≤ 18*count (remain L b)) :
    remain L j ≤ 2*remain L b ∧
    10000*remain L b ≤ 9999*remain L j ∧ n ≤ horizon (remain L j) := by
  have hs' : 0 ≤ remain L b := by linarith
  have h₁ : remain L j = remain L b+β*n := by
    unfold remain
    rw [hb,Nat.cast_add]
    ring
  have h₂ : remain L b ≤ 200*(n:ℝ) :=
    (count_low hs).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) (by norm_num))
  have h₃ : 100*(n:ℝ) ≤ 18*remain L b := by
    have h₄ : (n:ℝ) ≤ 18*count (remain L b) := by exact_mod_cast hu
    linarith only [h₄,count_high hs']
  have h₅ := mul_le_mul_of_nonneg_right beta_lower (Nat.cast_nonneg (α:=ℝ) n)
  have h₆ := mul_le_mul_of_nonneg_right beta_upper (Nat.cast_nonneg (α:=ℝ) n)
  refine ⟨by linarith only [hs,h₁,h₃,h₆],by linarith only [hs,h₁,h₂,h₅],Nat.le_floor ?_⟩
  linarith only [h₁,h₃,h₅,hs]

theorem First.early (p : First A E L x a b y e)
    (hQ : 1 ≤ Q) (hA : 1000000*Q ≤ A) (hE : 1 ≤ E) (hL : 1 ≤ L)
    (hx : 0 < x) (hb : (b:ℝ) ≤ L/4) : Test A Q E L 0 x := by
  have ha : 1000000 ≤ A := by linarith only [hQ,hA]
  have ha' : 0 ≤ A := by linarith only [ha]
  have ht := p.buffer ha hE hL
  have he : remain L 0 = L := by simp [remain]
  have h₁ := barrier_lower ha' (zero_le_one.trans hE) (zero_le_one.trans hL) (le_refl L)
  have hs : 0 ≤ size E L := sqrt_nonneg _
  have h₀ : seed A E L 0 = 0 := by
    rw [seed,he,Nat.cast_zero,Nat.ceil_eq_zero]
    linarith only [h₁,mul_nonneg ha' hs]
  unfold Test
  dsimp only
  rw [he,h₀,scale_self _ (zero_le_one.trans hL)]
  refine ⟨by linarith only [hL],ht.2.trans (remain_le _ _),hx,
    0,x,a,b,y,e,le_rfl,slope_zero.le,by simp [slope_zero],by simp [slope_zero],
    p.path,Nat.le_floor hb,p.cap,?_⟩
  rw [Nat.cast_zero,sub_zero,sub_zero]
  apply le_trans _ p.hit
  apply le_trans _ (barrier_lower ha' (zero_le_one.trans hE)
    (zero_le_one.trans hL) (remain_le _ _))
  exact mul_le_mul_of_nonneg_right (by linarith only [hQ,hA]) hs

theorem First.late (p : First A E L x a b y e)
    (hQ : 1 ≤ Q) (hA : 1000000*Q ≤ A) (hE : 1 ≤ E) (hL : 1 ≤ L)
    (hx : 0 < x) (he : M = count (remain L b)) (hc : 16*a+18*M < 9*b)
    (q : Cross x a b y e (bottom a b M) (bottom a b M+9*M) j) :
    j ∈ indexSet L ∧ remain L j ≤ 2*remain L b ∧ Test A Q E L j x := by
  have ha : 1000000 ≤ A := by linarith only [hQ,hA]
  have ha' : 0 ≤ A := by linarith only [ha]
  obtain ⟨hs,h₁⟩ := p.buffer ha hE hL
  have hs' : 0 ≤ remain L b := by linarith only [hs]
  obtain ⟨i,z,f,v,n,g,r,t,hi,hj,hf,c,h₂,h₃⟩ := q
  unfold bottom at h₂ h₃
  have hl : M < n := by omega
  have hj' : j < b := by omega
  have h₄ := p.prior r (by omega) hj' (by omega)
  have h₅ := remain_anti L hj'.le
  have h₆ := (h₄.trans_le (barrier_anti ha' (zero_le_one.trans hE) h₅ L)).trans_le p.hit
  have hv : 2*v ≤ n := by
    rw [hi,hj,Nat.cast_add,Nat.cast_add] at h₆
    exact_mod_cast (show 2*(v:ℝ) ≤ n by linarith only [h₆])
  have hu : n ≤ 18*M := by omega
  rw [he] at hu hl
  obtain ⟨hr,hg,hh⟩ := extra_geometry hj hs hl.le hu
  have hr' : 0 < remain L j := by linarith only [hs,h₅]
  refine ⟨?_,hr,hr',h₁.trans h₅,?_⟩
  · apply mem_range.mpr
    apply Nat.lt_ceil.mpr
    unfold remain at hr'
    linarith only [hr',mul_le_mul_of_nonneg_right beta_lower (Nat.cast_nonneg (α:=ℝ) j)]
  have h₇ : seed A E L j ≤ i := Nat.ceil_le.mpr (by linarith only [h₄])
  have h₈ : (j:ℝ)/2-barrier A E L (remain L j) ≤ seed A E L j := Nat.le_ceil _
  have h₉ : (g:ℝ) ≤ E := (Nat.cast_le.mpr (show g ≤ e by omega)).trans p.cap
  have hlo : slope i j ≤ 1 := (contract c.1).trans
    (pow_le_one₀ (by norm_num) (by norm_num))
  have hhi : (z:ℝ) ≤ slope i j*x+16 := by
    linarith only [c.2,show 0 ≤ 16*(15/16:ℝ)^i by positivity]
  refine ⟨hx,i,z,v,n,y,g,h₇,hlo,r.lower,hhi,t,hh,h₉,?_⟩
  have hk := barrier_gap (zero_le_one.trans hQ) hA (zero_le_one.trans hE) hs' hg L
  have he₁ : (a:ℝ) = i+v := by exact_mod_cast hi
  have he₂ : (b:ℝ) = j+n := by exact_mod_cast hj
  linarith only [hk,p.hit,h₈,he₁,he₂]

theorem First.shots (p : First A E L x a b y e)
    (hQ : 1 ≤ Q) (hA : 1000000*Q ≤ A) (hE : 1 ≤ E) (hL : 1 ≤ L)
    (hx : 0 < x) (hb : L/4 < b) :
    ∃ S : Finset ℕ, S.card = count (remain L b) ∧
      ∀ j ∈ S, j ∈ indexSet L ∧ remain L j ≤ 2*remain L b ∧ Test A Q E L j x := by
  have ha : 1000000 ≤ A := by linarith only [hQ,hA]
  have ha' : 0 ≤ A := by linarith only [ha]
  have hs := (p.buffer ha hE hL).1
  have hs' : 0 ≤ remain L b := by linarith only [hs]
  let M := count (remain L b)
  have h₁ := (barrier_lower ha' (zero_le_one.trans hE)
    (zero_le_one.trans hL) (remain_le _ _)).trans p.hit
  have h₂ : 100*(M:ℝ) ≤ L := (count_high hs').trans (remain_le _ _)
  have hc : 16*a+18*M < 9*b := by
    exact_mod_cast (show 16*(a:ℝ)+18*M < 9*b by
      linarith only [h₁,h₂,hb,hL,mul_nonneg ha' (show 0 ≤ size E L from sqrt_nonneg _)])
  obtain ⟨S,hS,hh⟩ := passages p.path (c:=bottom a b M) (M:=M)
    (by unfold bottom; omega) (by unfold bottom; omega)
  exact ⟨S,hS,fun j hj => p.late hQ hA hE hL hx rfl hc (hh j hj)⟩

end Bounds.Variable
